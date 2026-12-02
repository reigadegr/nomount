#include <linux/init.h>
#include <linux/fs.h>
#include <linux/file.h>
#include <linux/namei.h>
#include <linux/cred.h>
#include <linux/xattr.h>
#include <linux/module.h>
#include <linux/random.h>
#include "nomount.h"

/*** Helpers ***/

static bool nm_block_isolated_uids = false;
static __always_inline bool nm_is_uid_blocked(uid_t target_uid)
{
    struct nm_uid_array *arr;

    if (unlikely(READ_ONCE(nm_block_isolated_uids))) {
        uid_t app_id = target_uid % 100000U;
        if (app_id >= 90000U && app_id <= 99999U) return true;
    }

    if (likely(!rcu_access_pointer(nm_uids)))
        return false;

    rcu_guard();
    if ((arr = rcu_dereference(nm_uids)) && nm_uid_bloom_test(arr, target_uid)) {
        for (int i = 0; i < arr->count; i++) {
            if (arr->uids[i] == target_uid)
                return true;
        }
    }
    return false;
}

static __always_inline bool nm_child_matches(struct nm_leaf *leaf, const char *name, size_t len)
{
    if (unlikely(!len || leaf->child_len != len)) return false;
    const char *child_name = nm_get_child_name(leaf);
    return child_name[0] == name[0] && child_name[len - 1] == name[len - 1] && !memcmp(child_name, name, len);
}

static __always_inline u32 nm_child_frag(u32 hash)
{
    return (hash >> 16) & 0xFFFF;
}

static bool nm_rules_overlap(const struct nm_rule *a, const struct nm_rule *b)
{
    unsigned int lo = max(a->target_uid, b->target_uid), hi = min(a->uid_end, b->uid_end);
    if (lo > hi) return false;
    if (a->deny_start > b->deny_start) swap(a, b);
    if (a->deny_start && a->deny_start <= lo && lo <= a->deny_end) {
        if (a->deny_end >= hi) return false;
        lo = a->deny_end + 1;
    }
    return !(b->deny_start && b->deny_start <= lo && b->deny_end >= hi);
}

static struct nm_rule *nm_select_rule(struct nm_leaf *leaf, unsigned int uid)
{
    struct nm_rule_array *arr = rcu_dereference_check(leaf->rules, lockdep_is_held(&nm_mutex));
    struct nm_rule *fallback = NULL;
    if (!arr) return NULL;
    if (!arr->uid_count) return arr->rules;

    struct nm_rule *r = arr->rules, *end = r + arr->count;
    if (arr->uid_count != arr->count) fallback = r++;
    while (r < end) {
        if (r->target_uid > uid) break;
        if (uid <= r->uid_end) {
            if (r->deny_start && uid >= r->deny_start && uid <= r->deny_end) { r++; continue; }
            return r;
        }
        r++;
    }
    return fallback;
}

static inline u32 nm_name_hash(const char *name, size_t len)
{
    return full_name_hash((const void *)(unsigned long)NM_MAGIC_SIG, name, len);
}

static struct nm_leaf *nm_find_leaf_in_dir(struct nm_dir_node *dir_node, const char *name, size_t len)
{
    struct nm_child_array *children;
    struct nm_child *entries;
    u32 hash, bucket, i;

    if (!dir_node || !(children = rcu_dereference_check(dir_node->children, lockdep_is_held(&nm_mutex))))
        return NULL;
    entries = nm_entries(children);
    hash = nm_name_hash(name, len);
    if (!children->bucket_slots) {
        for (i = 0; i < children->count; i++)
            if (entries[i].hash == hash && nm_child_matches(entries[i].leaf, name, len))
                return entries[i].leaf;
        return NULL;
    }
    bucket = nm_child_bucket(children, hash);
    for (i = children->starts[bucket]; i < children->starts[bucket + 1]; i++)
        if (entries[i].hash == hash && nm_child_matches(entries[i].leaf, name, len))
            return entries[i].leaf;
    return NULL;
}

static bool nm_backing_gone(struct dentry *d)
{
    struct inode *inode = READ_ONCE(d->d_inode);
    return !inode || inode->i_nlink == 0;
}

/*
 * 隐藏名字上 mkdir 建出来的目录（影子）落在同级容器里，容器按 uid 区分。
 * 容器不用点前缀：外置存储根目录的点开头目录会被 MediaProvider 慢速处理、
 * 事后还会被它的清理策略删掉，内核侧只剩下对不上的僵尸正 dentry。
 */
#define NM_SHADOW_PREFIX "nomount.shadow-"

static bool nm_is_shadow_container(const char *name, int len)
{
    return len > (int)sizeof(NM_SHADOW_PREFIX) - 1 && !memcmp(name, NM_SHADOW_PREFIX, sizeof(NM_SHADOW_PREFIX) - 1);
}

/*
 * 不拿 inode 锁解析 parent 下的一个名字。调用方可能正拿着这个目录的锁：
 * mkdir 持写锁，readdir 和路径走查的慢查找都持读锁——6.2 起
 * lookup_one_len_unlocked 实际会再拿一次读锁（名字里的 unlocked 骗人），
 * 锁上叠锁就是死锁。语义对齐 lookup_one_qstr_excl：命中缓存先过
 * revalidate，未命中交给文件系统自己的 lookup，fuse 的 d_add 会把
 * dentry 挂进哈希。
 */
static struct dentry *nm_lookup_one_nolock(struct dentry *parent, const char *name, int len)
{
    struct inode *inode = d_inode(parent);
    struct dentry *dentry, *old;
    struct qstr q = QSTR_INIT(name, len);

    if (!inode || !inode->i_op->lookup) return ERR_PTR(-ENOTDIR);
    q.hash = full_name_hash(parent, name, len);
    if (unlikely(parent->d_flags & DCACHE_OP_HASH)) {
        if (parent->d_op->d_hash(parent, &q) < 0) return ERR_PTR(-EINVAL);
    }

    dentry = d_lookup(parent, &q);
    if (dentry) {
        /* fs/namei.c 里的 d_revalidate 是文件内内联，这里照抄一份语义：
         * 有 revalidate 就问 dentry 自己的 dops（版本分叉交给
         * nm_call_orig_revalidate），没有就视为有效。 */
        int err = 1;

        if (unlikely(dentry->d_flags & DCACHE_OP_REVALIDATE))
            err = nm_call_orig_revalidate(dentry->d_op, d_inode(parent), &q, dentry, 0);
        if (err > 0) return dentry;
        if (!err) d_invalidate(dentry);
        dput(dentry);
    }
    if (!(dentry = d_alloc(parent, &q))) return ERR_PTR(-ENOMEM);
    old = inode->i_op->lookup(inode, dentry, 0);
    if (unlikely(old)) { dput(dentry); dentry = old; }
    return dentry;
}

/*
 * 找本 fsuid 的影子目录：容器和影子两次 dcache 查找，容器不存在时一次负缓存
 * 之后连慢路径都不走。影子还没建出来时返回 NULL。
 */
static struct dentry *nm_lookup_shadow(struct dentry *parent, const struct qstr *name, uid_t fsuid)
{
    char buf[sizeof(NM_SHADOW_PREFIX) + 10];
    struct dentry *container, *child;
    int len;

    len = snprintf(buf, sizeof(buf), NM_SHADOW_PREFIX "%u", fsuid);
    if (unlikely(len >= sizeof(buf))) return NULL;
    container = nm_lookup_one_nolock(parent, buf, len);
    if (IS_ERR(container)) return NULL;
    if (!d_is_dir(container)) { dput(container); return NULL; }

    child = nm_lookup_one_nolock(container, name->name, name->len);
    dput(container);
    if (IS_ERR(child) || !d_is_dir(child)) {
        if (!IS_ERR(child)) dput(child);
        return NULL;
    }
    return child;
}

static bool nm_resolve_rule_from_leaf(struct nm_leaf *leaf, uid_t fsuid, struct nm_rule_info *out)
{
    struct nm_rule *rule = nm_select_rule(leaf, fsuid);
    if (!rule) return false;

    out->flags = rule->flags;
    out->v_ino = leaf->v_ino;
    out->r_path = rule->r_path;
    out->this_dir = (rule->flags & NM_FLAG_IS_DIR) ? leaf->this_dir : NULL;
    out->key = (unsigned long)(out->this_dir ? (void *)out->this_dir : (void *)leaf);
    out->leaf = (rule->flags & (NM_FLAG_IS_DIR | NM_FLAG_WHITEOUT)) ? NULL : leaf;
    if (out->leaf) atomic_inc(&out->leaf->refs);
    if (out->r_path.dentry) path_get(&out->r_path);
    if (out->this_dir) atomic_inc(&out->this_dir->refs);
    return true;
}

static int nm_rebind_path(struct nm_rule_info *rule_info)
{
    struct dentry *dentry = rule_info->r_path.dentry;
    struct inode *old_inode = d_backing_inode(dentry), *new_inode;
    struct dentry *parent, *new;
    const char *name;
    unsigned seq;
    u16 len;
    umode_t want;

    if (!nm_backing_gone(dentry)) return 0;

    /*
     * 绑定时记下的那个 inode 已经不能用了，有两种形态：unlink 之后 nlink
     * 掉到 0，以及 dentry 就地变负。后者不是边角情况——「删掉整个目录再把
     * 暂存目录改名过来」这种覆盖方式（模块更新、开机脚本动态生成内容都用
     * 它）留下的就是负 dentry。
     *
     * 旧实现在这里先判 !old_inode 直接 -ENOENT，等于把最常见的那一类当成
     * 永久失效：规则还在、父目录还在、名字也没变，只是内容换了个 inode，
     * 却再也读不到，只能重新下发规则或重启才能恢复。而 nm_backing_gone()
     * 本来就把负 dentry 报成 gone，语义上正是「该重绑」。
     *
     * 负 dentry 没有旧 inode 可以参照类型，改用规则自己声明的类型，少掉这
     * 层约束就可能把同名的目录当成文件映射过来。
     */
    if (old_inode)
        want = old_inode->i_mode & S_IFMT;
    else if (rule_info->flags & NM_FLAG_IS_DIR)
        want = S_IFDIR;
    else if (rule_info->flags & NM_FLAG_WHITEOUT)
        return -ENOENT;
    else
        want = S_IFREG;

    for (;;) {
        seq = raw_seqcount_begin(&dentry->d_seq);
        parent = dget_parent(dentry);
        name = dentry->d_name.name;
        len = dentry->d_name.len;
        if (!read_seqcount_retry(&dentry->d_seq, seq)) break;
        dput(parent);
    }

    /* 父目录自己也不在了，那就真的救不回来。 */
    if (!d_backing_inode(parent)) {
        dput(parent);
        return -ENOENT;
    }

    new = nm_lookup_one_len_unlocked(name, parent, len);
    dput(parent);
    if (IS_ERR(new)) return PTR_ERR(new);

    new_inode = d_backing_inode(new);
    if (!d_is_positive(new) || new->d_sb != dentry->d_sb || !new_inode || nm_inode_is_virtual(new_inode) || d_mountpoint(new) || ((new_inode->i_mode ^ want) & S_IFMT)) {
        dput(new);
        return -ENOENT;
    }

    dput(rule_info->r_path.dentry);
    rule_info->r_path.dentry = new;
    return 0;
}

static void nm_dir_rcu_free(struct rcu_head *head)
{
    struct nm_dir_node *dir = container_of(head, struct nm_dir_node, rcu);
    if (dir->pinned_dentry) dput(dir->pinned_dentry);
    kfree(rcu_dereference_raw(dir->children));
    kfree(dir);
}

static void nm_dir_put(struct nm_dir_node *dir_node)
{
    if (dir_node && atomic_dec_and_test(&dir_node->refs))
        call_rcu(&dir_node->rcu, nm_dir_rcu_free);
}

static inline void nm_destroy_virtual_inode(struct inode *inode)
{
    struct nm_inode_info *info = READ_ONCE(inode->i_private);
    if (!info) return;

    WRITE_ONCE(inode->i_private, NULL);
    if (info->r_file) fput(info->r_file);
    if (inode->i_op == &nm_file_iops) nm_leaf_put(info->leaf);
    else nm_dir_put(info->dir_node);
    if (info->r_path.dentry) path_put(&info->r_path);
    kfree_rcu(info, rcu);
}

static inline void nm_destroy_hijacked_inode(struct inode *inode)
{
    struct nm_dir_ops *ops = nm_get_nm_iop(smp_load_acquire(&inode->i_op));
    struct nm_dir_node *node;

    if (!ops && !(ops = nm_get_nm_fop(smp_load_acquire(&inode->i_fop)))) return;
    if (!(node = xchg(&ops->dir_node, NULL))) return;

    if (inode->i_op == &ops->fake_iop) smp_store_release(&inode->i_op, ops->orig_iop);
    if (inode->i_fop == &ops->fake_fop) smp_store_release(&inode->i_fop, ops->orig_fop);
    nm_dir_put(node);
    kfree_rcu(ops, rcu);
}

struct nm_proxy_ctx {
    struct dir_context ctx;
    struct dir_context *orig_ctx;
    struct nm_dir_node *dir_node;
    uid_t fsuid;
    bool emitted;
    bool native_view;
};

static bool nm_rule_needs_readdir(struct nm_leaf *leaf, struct nm_rule *rule)
{
    return !leaf->native_file || rule->flags || !S_ISREG(d_backing_inode(rule->r_path.dentry)->i_mode);
}

static NM_ACTOR_RET nm_actor_proxy(struct dir_context *ctx, const char *name, int namelen, loff_t offset, u64 ino, unsigned int d_type)
{
    struct nm_proxy_ctx *proxy = container_of(ctx, struct nm_proxy_ctx, ctx);
    struct dir_context *orig_ctx = proxy->orig_ctx;
    NM_ACTOR_RET ret;

    if (likely(namelen > 0 && !(namelen <= 2 && name[0] == '.' && (namelen == 1 || name[1] == '.')))) {
        /* 影子容器是模块自己的地盘，root 留着排障，别的视图里不出现。 */
        if (unlikely(nm_is_shadow_container(name, namelen) && proxy->fsuid)) {
            proxy->ctx.pos = offset;
            return NM_ACTOR_CONTINUE;
        }
        rcu_guard();
        struct nm_leaf *leaf = nm_find_leaf_in_dir(proxy->dir_node, name, namelen);
        struct nm_rule *rule = leaf ? nm_select_rule(leaf, proxy->fsuid) : NULL;
        if (unlikely(rule && (!proxy->native_view || nm_rule_needs_readdir(leaf, rule)))) {
            proxy->ctx.pos = offset;
            return NM_ACTOR_CONTINUE;
        }
    }

    orig_ctx->pos = proxy->ctx.pos;
    ret = orig_ctx->actor(orig_ctx, name, namelen, offset, ino, d_type);
    proxy->ctx.pos = orig_ctx->pos;
    proxy->emitted = true;

    return ret;
}

static inline unsigned char nm_mode_to_dtype(umode_t mode)
{
	switch (mode & S_IFMT) {
	case S_IFREG:  return DT_REG;
	case S_IFDIR:  return DT_DIR;
	case S_IFLNK:  return DT_LNK;
	case S_IFCHR:  return DT_CHR;
	case S_IFBLK:  return DT_BLK;
	case S_IFIFO:  return DT_FIFO;
	case S_IFSOCK: return DT_SOCK;
	default:       return DT_UNKNOWN;
	}
}

static inline void nm_emit_virtual_children(struct dir_context *ctx, struct nm_dir_node *dir_node, uid_t fsuid, bool native_view)
{
	if (!dir_node) return;

	u32 index = 0;
	if (nm_is_virtual_pos(ctx->pos)) {
		index = nm_unpack_pos(ctx->pos);
		u32 frag = nm_unpack_frag(ctx->pos);
		if (frag) {
			rcu_guard();
			struct nm_child_array *array = rcu_dereference(dir_node->children);
			if (array) {
				if (index >= (u32)array->count || nm_child_frag(nm_entries(array)[index].hash) != frag) {
					for (u32 i = 0; i < (u32)array->count; i++)
						if (nm_child_frag(nm_entries(array)[i].hash) == frag) { index = i; break; }
				}
			}
		}
	}

	for (u32 id = index; ; id++) {
		char name_buf[NAME_MAX + 1];
		struct nm_leaf *shadow_leaf = NULL;
		struct dentry *shadow_parent = NULL;
		int name_len = 0;
		unsigned long v_ino = 0;
		unsigned char d_type = 0;
		bool do_emit = false, has_more = false;
		u32 cur_frag = 0, next_frag = 0;

		rcu_read_lock();
		struct nm_child_array *array = rcu_dereference(dir_node->children);
		if (array && id < (u32)array->count) {
			struct nm_leaf *leaf = nm_entries(array)[id].leaf;
			struct nm_rule *rule = nm_select_rule(leaf, fsuid);
			cur_frag = nm_child_frag(nm_entries(array)[id].hash);
			has_more = true;
			if (rule && (!native_view || nm_rule_needs_readdir(leaf, rule))) {
				if (rule->flags & NM_FLAG_WHITEOUT) {
					/* whiteout 名下被 mkdir 建出过影子的话，这个名字
					 * 对本 fsuid 就是存在的，也得发出去。影子的有无要问
					 * dcache，留到 RCU 段外面再查。 */
					if (leaf->anchor.dentry) {
						name_len = leaf->child_len;
						if (likely(name_len <= NAME_MAX)) {
							memcpy(name_buf, nm_get_child_name(leaf), name_len);
							v_ino = leaf->v_ino;
							atomic_inc(&leaf->refs);
							shadow_leaf = leaf;
							shadow_parent = READ_ONCE(dir_node->pinned_dentry);
							if (shadow_parent) dget(shadow_parent);
						}
					}
				} else {
					name_len = leaf->child_len;
					if (likely(name_len <= NAME_MAX)) {
						struct inode *r_inode = rule->r_path.dentry ? d_backing_inode(rule->r_path.dentry) : NULL;
						memcpy(name_buf, nm_get_child_name(leaf), name_len);
						v_ino = leaf->v_ino;
						d_type = r_inode ? nm_mode_to_dtype(r_inode->i_mode) : DT_DIR;
						do_emit = true;
					}
				}
			}
			if (id + 1 < (u32)array->count) next_frag = nm_child_frag(nm_entries(array)[id + 1].hash);
		}
		rcu_read_unlock();
		if (!has_more) break;

		if (shadow_leaf) {
			struct dentry *child;

			if (shadow_parent && (child = nm_lookup_shadow(shadow_parent, &(struct qstr)QSTR_INIT(name_buf, name_len), fsuid))) {
				d_type = nm_mode_to_dtype(d_backing_inode(child)->i_mode);
				do_emit = true;
				dput(child);
			}
			nm_leaf_put(shadow_leaf);
		}
		if (shadow_parent) dput(shadow_parent);

		ctx->pos = nm_pack_pos(id, cur_frag);
		if (do_emit && !dir_emit(ctx, name_buf, name_len, v_ino, d_type)) break;
		ctx->pos = nm_pack_pos(id + 1, next_frag);
	}
}

static inline umode_t nm_visible_mode(umode_t mode) { return mode & ~(S_ISUID | S_ISGID); }

/*
 * 两条路径是否指的是同一个东西。
 *
 * 不能只比指针：nm_rebind_path 在 backing 被删重建之后会把 r_path.dentry
 * 换成新 lookup 出来的对象，而规则里存的还是旧指针。指针不等但同父同名，
 * 语义上就是同一条路径，此时应该判「仍然匹配」；否则会永久失配，每轮都
 * 重建一次 dentry——正是要消除的那种开销。
 * 这与 nm_binding_matches_rule 里对文件规则的判法保持一致。
 */
static bool nm_path_same(const struct path *a, const struct path *b)
{
    const struct dentry *da = a->dentry, *db = b->dentry;

    if (da == db) return true;
    if (!da || !db) return false;
    return da->d_parent == db->d_parent && da->d_name.len == db->d_name.len &&
           !memcmp(da->d_name.name, db->d_name.name, da->d_name.len);
}

/*
 * 给 dentry 盖上当前视图的代。
 *
 * 只在「规则对 uid 不敏感」时盖：一个路径若配了多条按 uid 区分的规则，
 * 不同 fsuid 该看到不同内容，必须每次都走完整判定，不能被 stamp 短路。
 * uid_count == 0 表示只有一条对所有 uid 生效的规则（或纯透传的锚点），
 * 同一代内视图唯一，可以放心缓存。
 *
 * 空 dentry（negative）故意不打戳：它记的是「这里没有东西」，而 backing
 * 目录里随时可能被创建同名文件，VFS 创建时只会 invalidate backing 那一侧
 * 的 dentry，不会通知我们这份。这类重建只要一次 lookup，本来也不贵。
 */
static inline void nm_stamp_dentry(struct dentry *dentry, bool uid_sensitive,
                                   const struct dentry_operations *orig_dops)
{
    uid_t fsuid;

    if (!dentry || IS_ERR(dentry)) return;
    /* 只给有 inode 的 dentry 打戳。负 dentry 记的是「这里没东西」，而 backing
     * 里随时可能新建文件，VFS 只会 invalidate 它那一侧，缓存住就成了永久隐藏。 */
    if (!READ_ONCE(dentry->d_inode)) return;
    /* 原文件系统自己拿 d_time 做一致性验证（FUSE auto_cache 之类），占了就会
     * 破坏它的检查。这类 dentry 退回逐次验证。 */
    if (orig_dops && orig_dops->d_revalidate) return;
    /* 32 位内核装不下 fsuid，只能对按 uid 区分的路径放弃缓存。 */
    if (!NM_STAMP_HAS_UID && uid_sensitive) return;

    fsuid = current_fsuid().val;
    WRITE_ONCE(dentry->d_time, nm_view_stamp(nm_is_uid_blocked(fsuid), fsuid));
}

/*
 * 给「名下没有东西」这个结论也盖一个戳。
 *
 * nm_stamp_dentry() 不敢碰负 dentry 是有道理的：对普通目录项来说，负的意思
 * 是「backing 里暂时没有」，而 backing 随时可能被别的进程补上同名文件，缓存
 * 住就成了永久隐藏。但 whiteout 命中的负 dentry 不一样——它的意思是「这个
 * 名字对本 uid 就不该存在」，backing 里出现什么都改变不了结论，唯一能让它
 * 失效的只有本 uid 的影子被建出来，而那是我们自己干的活（nm_mkdir_whiteout
 * 会先把戳抹掉）。
 *
 * 不盖这个戳的代价是可测的：负 dentry 走不了快路径，每次 stat 都要重新匹配
 * 规则、再查一遍影子，实测比真的不存在的路径慢 160ns（1029 对 869）。同一
 * 个目录下两条同样报 ENOENT 的路径，一条贵 18%，隐藏这件事就写在计时里了。
 */
static inline void nm_stamp_negative(struct dentry *dentry, bool uid_sensitive,
                                     const struct dentry_operations *orig_dops)
{
    uid_t fsuid;

    if (!dentry || IS_ERR(dentry) || READ_ONCE(dentry->d_inode)) return;
    if (orig_dops && orig_dops->d_revalidate) return;
    if (!NM_STAMP_HAS_UID && uid_sensitive) return;

    fsuid = current_fsuid().val;
    WRITE_ONCE(dentry->d_time, nm_view_stamp(nm_is_uid_blocked(fsuid), fsuid));
}

/*
 * dentry 上的 stamp 是否仍然代表当前视图。
 *
 * 代没变、blocked 态没变，说明规则集和身份都跟建视图时一样，绑定必然仍然
 * 成立。虚拟 inode 额外确认一下 backing 还在：规则指向的文件被删掉之后必须
 * 走慢路径重新绑定，不能一直指着一条已经没有链接的 inode。
 */
static bool nm_stamp_live(struct dentry *dentry, struct inode *inode)
{
    unsigned long stamp = READ_ONCE(dentry->d_time);
    struct nm_inode_info *info;
    uid_t fsuid;
    bool alive = true;

    fsuid = current_fsuid().val;
    if (!stamp || stamp != nm_view_stamp(nm_is_uid_blocked(fsuid), fsuid))
        return false;
    if (!inode || !nm_inode_is_virtual(inode))
        return true;

    rcu_read_lock();
    info = rcu_dereference(inode->i_private);
    if (info && info->r_path.dentry && unlikely(nm_backing_gone(info->r_path.dentry)))
        alive = false;
    rcu_read_unlock();
    return alive;
}

static void nm_init_prealloc_inode(struct inode *inode, struct nm_inode_info *info, unsigned long v_ino)
{
    struct inode *r_inode = info->r_path.dentry ? d_backing_inode(info->r_path.dentry) : NULL;

    inode->i_ino = v_ino;
    inode->i_private = info;
    inode->i_mode   = r_inode ? nm_visible_mode(r_inode->i_mode) : (S_IFDIR | 0755);
    inode->i_size   = r_inode ? i_size_read(r_inode) : 4096;
    inode->i_blocks = r_inode ? r_inode->i_blocks  : 8;
    inode->i_uid    = r_inode ? r_inode->i_uid     : GLOBAL_ROOT_UID;
    inode->i_gid    = r_inode ? r_inode->i_gid     : GLOBAL_ROOT_GID;
    inode->i_op     = (r_inode && !S_ISDIR(r_inode->i_mode)) ? &nm_file_iops : &nm_dir_iops;

    if (r_inode && !S_ISDIR(r_inode->i_mode))
#if LINUX_VERSION_CODE >= KERNEL_VERSION(6, 16, 0)
        inode->i_fop = (r_inode->i_fop && r_inode->i_fop->mmap_prepare) ? &nm_file_fops_mmap_prepare : &nm_file_fops;
#else
        inode->i_fop = &nm_file_fops;
#endif
    else
        inode->i_fop = &nm_dir_fops;

    if (r_inode) {
        nm_sync_inode_times(inode, r_inode);
        inode->i_mapping = r_inode->i_mapping;
    }
    inode->i_flags |= S_PRIVATE | S_NOATIME | S_NOCMTIME | S_NOSEC;
    if (!S_ISLNK(inode->i_mode)) inode->i_opflags |= IOP_NOFOLLOW;
}

static bool nm_inode_matches_attrs(struct inode *inode, struct inode *r_inode)
{
    return !r_inode || nm_inode_is_new(inode) || (inode->i_mode == nm_visible_mode(r_inode->i_mode) && uid_eq(inode->i_uid, r_inode->i_uid) && gid_eq(inode->i_gid, r_inode->i_gid));
}

static bool nm_inode_matches_binding(struct inode *inode, const struct path *path, const void *node, bool opaque)
{
    struct nm_inode_info *info = READ_ONCE(inode->i_private);
    struct inode *r_inode;

    if (!info || info->node != node || !nm_path_same(&info->r_path, path) || (node && info->opaque != opaque))
        return false;
    r_inode = path->dentry ? d_backing_inode(path->dentry) : NULL;
    return nm_inode_matches_attrs(inode, r_inode);
}

static bool nm_binding_matches_rule(struct inode *inode, const struct nm_rule *rule)
{
    struct nm_inode_info *info = READ_ONCE(inode->i_private);
    struct dentry *d;
    struct inode *r_inode;

    if (!info || info->backing_child || inode->i_op != &nm_file_iops || info->opaque)
        return false;
    d = READ_ONCE(info->r_path.dentry);
    if (!d || nm_backing_gone(d))
        return false;
    if (d != rule->r_path.dentry) {
        struct dentry *rd = rule->r_path.dentry;
        if (d->d_parent != rd->d_parent || d->d_name.len != rd->d_name.len ||
            memcmp(d->d_name.name, rd->d_name.name, rd->d_name.len))
            return false;
    }
    r_inode = d_backing_inode(d);
    return nm_inode_matches_attrs(inode, r_inode);
}

static int nm_cached_inode_set(struct inode *inode, void *data) { return 0; }
static int nm_cached_inode_test(struct inode *inode, void *data)
{
    struct nm_inode_info *info = data;
    return nm_inode_is_virtual(inode) && nm_inode_matches_binding(inode, &info->r_path, info->node, info->opaque);
}

/*
 * 把重绑得到的新 dentry 写回已经缓存下来的虚拟 inode。
 *
 * nm_rebind_path() 改的是调用者栈上的 rule_info 副本，规则表里的 r_path 还
 * 指着被替换掉的旧对象。而 iget5_locked() 会因为「同父同名且属性一致」命中
 * 旧 inode 并直接复用它——旧 inode 的 info->r_path 仍是死 dentry。结果是
 * nm_stamp_live() 每轮都判「backing 没了」，快路径永远进不去：每次 stat 都
 * 走 drop + 二次 lookup + 重绑，开销退回改造前的水平，而且不会自愈。
 *
 * 旧 dentry 由规则表持有一份引用（nm_prepare_rule 的 kern_path），交换后
 * dput 的只是 inode 这一份，对象本身不会在此之前被释放，正在使用它的读者
 * 也不会踩空。并发材质化时用 cmpxchg 只允许一个写入者成功。
 */
static void nm_refresh_binding(struct inode *inode, const struct path *path)
{
    struct nm_inode_info *info = READ_ONCE(inode->i_private);
    struct dentry *old;

    if (!info || !path->dentry) return;
    old = READ_ONCE(info->r_path.dentry);
    if (old == path->dentry) return;

    path_get(path);
    if (cmpxchg(&info->r_path.dentry, old, path->dentry) == old)
        dput(old);
    else
        path_put(path);
}

static struct dentry *nm_materialize_rule(struct inode *dir, struct dentry *dentry,
                                          struct nm_rule_info *rule_info, unsigned int flags)
{
    struct nm_inode_info probe, *info = NULL;
    struct inode *inode;
    struct dentry *res = ERR_PTR(rule_info->backing_child ? -ENOMEM : -ENODATA);

    /*
     * 到这里的 dentry 不一定新鲜。create/mkdir/rename 的最终分量走的是
     * lookup_one_qstr_excl()，它命中的是负缓存里的哈希节点（我们自己在本函数
     * 末尾 d_add(dentry, NULL) 缓存下来的那个）；mkdir 之后的影子物化又拿着
     * 同一个 dentry 再进来一次。d_splice_alias() 一进门就
     * BUG_ON(!d_unhashed(dentry))，d_add() 则会把同一个节点二次插进哈希链。
     * 先把旧哈希摘掉，下面才谈得上「把这个名字变成正的」。
     */
    if (d_is_negative(dentry) && !d_unhashed(dentry))
        d_drop(dentry);

    if (rule_info->r_path.dentry) {
        int err = nm_rebind_path(rule_info);
        if (err) goto negative_dentry;
    }

    if (rule_info->flags & NM_FLAG_WHITEOUT) goto negative_dentry;
    if (flags & LOOKUP_RENAME_TARGET) { res = ERR_PTR(-EPERM); goto out; }

    probe = (struct nm_inode_info){
        .r_path = rule_info->r_path, .dir_node = rule_info->this_dir,
        .opaque = rule_info->this_dir && (rule_info->flags & NM_FLAG_OPAQUE),
        .backing_child = rule_info->backing_child,
        .shadow = rule_info->shadow,
    };
    if (rule_info->leaf) probe.leaf = rule_info->leaf;
    inode = iget5_locked(dir->i_sb, rule_info->key, nm_cached_inode_test, nm_cached_inode_set, &probe);
    if (!inode) goto out;

    if (nm_inode_is_new(inode)) {
        if (!(info = kmalloc(sizeof(*info), GFP_KERNEL))) { iget_failed(inode); goto out; }
        *info = probe;
        nm_init_prealloc_inode(inode, info, rule_info->v_ino);
        unlock_new_inode(inode);
    } else {
        /* 复用了上一个 inode：它的绑定可能还指着刚被重绑掉的旧对象。 */
        nm_refresh_binding(inode, &rule_info->r_path);
    }
    res = d_splice_alias(inode, dentry);
    if (!IS_ERR(res))
        nm_hijack_dentry_ops(dir, res ? res : dentry, true);
    if (info) return res;
    goto out;

negative_dentry:
    nm_hijack_dentry_ops(dir, dentry, true);
    d_add(dentry, NULL);
    res = NULL;
out:
    nm_dir_put(rule_info->this_dir);
    nm_leaf_put(rule_info->leaf);
    if (rule_info->r_path.dentry) path_put(&rule_info->r_path);
    return res;
}

/*** i_op / s_op / f_op Hijacking Hooks ***/
static struct dentry *nm_hijacked_lookup(struct inode *dir, struct dentry *dentry, unsigned int flags)
{
    const struct inode_operations *orig_iop;
    struct nm_rule_info rule_info = {0};
    struct nm_dir_ops *nm_iop = NULL;
    struct nm_leaf *leaf = NULL, *shadow_leaf = NULL;
    struct dentry *res, *target;
    bool found = false, has_leaf = false, uid_sensitive = false;

    rcu_read_lock();
    orig_iop = rcu_dereference(dir->i_op);
    if (likely((nm_iop = nm_get_nm_iop(orig_iop)))) {
        orig_iop = nm_iop->orig_iop;
        struct nm_dir_node *dir_node = rcu_dereference(nm_iop->dir_node);
        leaf = nm_find_leaf_in_dir(dir_node, dentry->d_name.name, dentry->d_name.len);
        has_leaf = leaf != NULL;
        if (has_leaf) {
            uid_t fsuid = current_fsuid().val;
            struct nm_rule_array *arr = rcu_dereference(leaf->rules);
            uid_sensitive = arr && arr->uid_count > 0;
            if (likely(!nm_is_uid_blocked(fsuid))) found = nm_resolve_rule_from_leaf(leaf, fsuid, &rule_info);
            /* whiteout 的 resolve 不带 leaf 引用，而解析影子要用它的 anchor，
             * 引用在这里拿好。 */
            if (found && (rule_info.flags & NM_FLAG_WHITEOUT)) {
                atomic_inc(&leaf->refs);
                shadow_leaf = leaf;
            }
        }
    }
    rcu_read_unlock();

    if (found) {
        /*
         * 创建路径（mkdir / open(O_CREAT)）要的是「这个名字此刻不存在」这个
         * 答案，别把影子物化出来。filename_create() 拿到正 dentry 就直接
         * -EEXIST 掉，连 i_op->mkdir 都不调——又一次把要藏的存在性说漏了。
         * 让 dentry 落成负的，下游 nm_hijacked_mkdir()/atomic_open() 才好把
         * 「影子已经在了」当成创建成功来处理。
         */
        if (shadow_leaf && !(flags & LOOKUP_CREATE) &&
            shadow_leaf->anchor.dentry && !nm_is_pseudo_fs(dir->i_sb)) {
            struct dentry *child;

            /*
             * 这个名字上被 mkdir 建出过影子目录（见 nm_mkdir_whiteout）：对
             * 建出影子的 uid，这里解析到影子，真实目录继续不可见；影子还没
             * 建过就还是老样子，按不存在回负 dentry。
             */
            if ((child = nm_lookup_shadow(dentry->d_parent, &dentry->d_name, current_fsuid().val))) {
                rule_info = (struct nm_rule_info){
                    .flags = NM_FLAG_IS_DIR,
                    .v_ino = shadow_leaf->v_ino,
                    .key = (unsigned long)child,
                    .r_path = { .mnt = mntget(shadow_leaf->anchor.mnt), .dentry = child },
                    .shadow = true,
                };
            }
        }
        nm_leaf_put(shadow_leaf);
        res = nm_materialize_rule(dir, dentry, &rule_info, flags);
        /* 材质化出来的是虚拟 inode，d_time 归我们自己用，不必问原 dops。 */
        nm_stamp_dentry(IS_ERR(res) ? NULL : (res ? res : dentry), uid_sensitive, NULL);
        return res;
    }

    if (likely(orig_iop && orig_iop->lookup)) {
        target = (res = orig_iop->lookup(dir, dentry, flags)) ? res : dentry;
        if (likely(!IS_ERR(target))) {
            /* 只有真被我们接管过 d_op 的 dentry 才打戳。没接管的可能还留着
             * 文件系统自己的 d_time 用途，不能动。 */
            if (has_leaf && !nm_is_pseudo_fs(dir->i_sb)) {
                nm_hijack_dentry_ops(dir, target, false);
                /* 原 dops 是上面这一步才记下来的，必须在这之后再取；否则首次
                 * 访问拿到 NULL，会误给带 d_revalidate 的 dentry 打戳。 */
                nm_stamp_dentry(target, uid_sensitive, nm_get_orig_dops(nm_iop));
            }
        }
        return res;
    }
    return ERR_PTR(-EOPNOTSUPP);
}

/*
 * 最终分量上是否有对本 fsuid 生效的规则。命中时把 whiteout 的结论带回去，
 * 规则自己拿到的引用在这里放掉——调用方只关心「命中没命中、是不是隐藏」。
 * 虚拟目录（重定向落点、影子目录）同样要问：写侧委托进去的名字不能绕过
 * 子规则。whiteout 命中时把 leaf 连引用交出去，调用方要拿它解析影子目录。
 */
static bool nm_match_child_rule(struct inode *dir, const struct qstr *name, bool *whiteout, struct nm_leaf **leaf_out)
{
    struct nm_rule_info rule_info = {0};
    struct nm_dir_node *dir_node = NULL;
    const struct inode_operations *iop;
    struct nm_leaf *leaf;
    uid_t fsuid = current_fsuid().val;
    bool matched = false;

    *whiteout = false;
    if (nm_is_uid_blocked(fsuid)) return false;

    rcu_read_lock();
    iop = rcu_dereference(dir->i_op);
    if (iop == &nm_dir_iops) {
        struct nm_inode_info *info = rcu_dereference(dir->i_private);
        dir_node = info ? READ_ONCE(info->dir_node) : NULL;
    } else {
        struct nm_dir_ops *nm_iop = nm_get_nm_iop(iop);
        if (nm_iop) dir_node = rcu_dereference(nm_iop->dir_node);
    }
    if ((leaf = nm_find_leaf_in_dir(dir_node, name->name, name->len))) {
        matched = nm_resolve_rule_from_leaf(leaf, fsuid, &rule_info);
        if (matched && (rule_info.flags & NM_FLAG_WHITEOUT) && leaf_out) {
            atomic_inc(&leaf->refs);
            *leaf_out = leaf;
        }
    }
    rcu_read_unlock();
    if (!matched) return false;

    *whiteout = (rule_info.flags & NM_FLAG_WHITEOUT) != 0;
    if (rule_info.r_path.dentry) path_put(&rule_info.r_path);
    nm_dir_put(rule_info.this_dir);
    nm_leaf_put(rule_info.leaf);
    return true;
}

static inline const struct inode_operations *nm_get_real_iop(struct inode *dir)
{
    const struct inode_operations *iop = smp_load_acquire(&dir->i_op);
    struct nm_dir_ops *ops = nm_get_nm_iop(iop);
    return ops ? ops->orig_iop : iop;
}

/* 虚拟目录（重定向落点、影子目录）背后的真实目录。 */
static struct inode *nm_virtual_real_dir(struct inode *dir)
{
    struct nm_inode_info *info = READ_ONCE(dir->i_private);

    return info && info->r_path.dentry ? d_backing_inode(info->r_path.dentry) : NULL;
}

/*
 * 创建路径不经过 lookup：FUSE 的 atomic_open 直接把 LOOKUP 请求发给守护进程，
 * 再把要回来的 dentry 正实例化。规则没有插手的时机，被隐藏的名字就这么以真实
 * 目录项的身份进了 dcache——此后 stat 全部命中缓存，问到的是文件系统自己的
 * d_revalidate，隐藏彻底漏掉。
 *
 * 所以最终分量在这里再过一遍规则：whiteout 且影子没建过给 -ENOENT；命中的名字
 * 自己跑一遍 lookup 物化出来（影子目录、重定向落点都走这里）。
 *
 * 注意不能「回 0 让 VFS 退回普通 lookup」：atomic_open 回 0 的意思是「名字已经
 * 查好了，文件留给调用方自己开」，VFS 只看 file->f_path.dentry 有没有填，没填
 * 就是 WARN + EIO——open(2) 一个影子目录正好会撞上这条路。
 */
static int nm_hijacked_atomic_open(struct inode *dir, struct dentry *dentry, struct file *file,
                                   unsigned int open_flag, umode_t create_mode)
{
    const struct inode_operations *orig_iop = nm_get_real_iop(dir);
    struct nm_leaf *leaf = NULL;
    struct dentry *res;
    bool whiteout;

    if (!nm_match_child_rule(dir, &dentry->d_name, &whiteout, &leaf)) {
        if (unlikely(!orig_iop || !orig_iop->atomic_open))
            return 0;
        return orig_iop->atomic_open(dir, dentry, file, open_flag, create_mode);
    }

    if (whiteout) {
        /* 影子目录建出来之后这个名字对本 fsuid 就是存在的：往下物化出来，
         * open 在目录上自然收 EISDIR。没影子就是这个 uid 侧的不存在。 */
        struct dentry *child = NULL;

        if (leaf && leaf->anchor.dentry && !nm_is_pseudo_fs(dir->i_sb))
            child = nm_lookup_shadow(dentry->d_parent, &dentry->d_name, current_fsuid().val);
        if (!child) { nm_leaf_put(leaf); return -ENOENT; }
        dput(child);
    }
    nm_leaf_put(leaf);

    res = nm_hijacked_lookup(dir, dentry, 0);
    if (IS_ERR(res))
        return PTR_ERR(res);
    file->f_path.dentry = dget(res ? res : dentry);
    return 0;
}

static int nm_iterate_view(struct file *file, struct dir_context *ctx, const struct file_operations *fop,
                           struct nm_dir_node *dir_node, bool native_view, bool opaque)
{
    struct file *real_file = native_view ? file : file->private_data;
    uid_t fsuid = current_fsuid().val;
    bool uid_blocked = nm_is_uid_blocked(fsuid);
    int res = 0;

    if (unlikely(nm_is_virtual_pos(ctx->pos)))
        goto emit_virtual;
    if ((opaque && !uid_blocked) || !real_file) {
        if (ctx->pos < 2 && !dir_emit_dots(file, ctx)) return 0;
        ctx->pos = nm_pack_pos(0, 0);
        goto emit_virtual;
    }
    if (unlikely(uid_blocked || !dir_node))
        return nm_call_iterate(real_file, ctx, fop);

    struct nm_proxy_ctx proxy_ctx = {
        .ctx.actor = nm_actor_proxy, .ctx.pos = ctx->pos, .orig_ctx = ctx,
        .dir_node = dir_node, .fsuid = fsuid, .native_view = native_view,
    };
    res = nm_call_iterate(real_file, &proxy_ctx.ctx, fop);
    ctx->pos = proxy_ctx.ctx.pos;
    if (res < 0 || proxy_ctx.emitted) return res;
    ctx->pos = nm_pack_pos(0, 0);

emit_virtual:
    if (likely(!uid_blocked))
        nm_emit_virtual_children(ctx, dir_node, fsuid, native_view);
    return res;
}

static int nm_hijacked_iterate_dir(struct file *file, struct dir_context *ctx)
{
    const struct file_operations *orig_fop;
    struct nm_dir_node *d, *dir_node = NULL;
    struct nm_dir_ops *nm_fop;
    int res;

    rcu_read_lock();
    orig_fop = rcu_dereference(file->f_op);
    if ((nm_fop = nm_get_nm_fop(orig_fop))) {
        orig_fop = nm_fop->orig_fop;
        if ((d = rcu_dereference(nm_fop->dir_node)) && rcu_access_pointer(d->children) && (READ_ONCE(d->readdir_count) || nm_is_virtual_pos(ctx->pos)) && atomic_inc_not_zero(&d->refs))
            dir_node = d;
    }
    rcu_read_unlock();

    if (unlikely(!orig_fop || !dir_node))
        return orig_fop ? nm_call_iterate(file, ctx, orig_fop) : -ENOTDIR;
    res = nm_iterate_view(file, ctx, orig_fop, dir_node, true, false);
    nm_dir_put(dir_node);
    return res;
}

static int nm_hijacked_unlink(struct inode *dir, struct dentry *dentry)
{
    const struct inode_operations *orig_iop;
    struct nm_dir_ops *nm_iop;
    struct nm_dir_node *dir_node;
    struct nm_leaf *leaf;
    struct nm_rule *rule;
    struct inode *inode = d_inode(dentry);
    uid_t fsuid = current_fsuid().val;
    int ret;

    if (unlikely(!inode))
        return -ENOENT;

    orig_iop = smp_load_acquire(&dir->i_op);
    if ((nm_iop = nm_get_nm_iop(orig_iop)))
        orig_iop = nm_iop->orig_iop;
    if (unlikely(!nm_iop || !nm_inode_is_virtual(inode) || nm_is_uid_blocked(fsuid)))
        goto do_real_unlink;

    if (!mutex_trylock(&nm_mutex)) return -EBUSY;
    dir_node = rcu_dereference_protected(nm_iop->dir_node, lockdep_is_held(&nm_mutex));
    leaf = nm_find_leaf_in_dir(dir_node, dentry->d_name.name, dentry->d_name.len);
    if (unlikely(!leaf || !(rule = nm_select_rule(leaf, fsuid)) || (!rule->target_uid && !rule->uid_end))) {
        mutex_unlock(&nm_mutex);
        goto do_real_unlink;
    }

    ret = nm_del_rule_locked(leaf->paths, leaf->v_len, rule->target_uid, rule->uid_end, rule->deny_start, rule->deny_end);
    mutex_unlock(&nm_mutex);
    if (ret)
        return ret;

    d_drop(dentry);
    return 0;

do_real_unlink:
    if (nm_inode_is_virtual(inode)) return -ENOENT;
    if (orig_iop && orig_iop->unlink)
        return orig_iop->unlink(dir, dentry);
    return -EPERM;
}

static int nm_hijacked_rename(IDMAP_ARG struct inode *old_dir, struct dentry *old_dentry,
                               struct inode *new_dir, struct dentry *new_dentry, unsigned int flags)
{
    const struct inode_operations *orig_iop;
    struct inode *old_inode = d_inode(old_dentry);
    struct inode *new_inode = d_inode(new_dentry);
    struct inode *r_new = new_dir;

    if ((old_inode && nm_inode_is_virtual(old_inode)) || (new_inode && nm_inode_is_virtual(new_inode)))
        return -EPERM;

    /* 新落点是虚拟目录（重定向、影子）时，fuse 拿到的是没有 nodeid 的虚拟
     * inode，必须换成它背后的真实目录再交回原实现。 */
    if (new_dir->i_op == &nm_dir_iops && !(r_new = nm_virtual_real_dir(new_dir)))
        return -ENOENT;
    orig_iop = nm_get_real_iop(old_dir);
    if (orig_iop && orig_iop->rename)
        return orig_iop->rename(IDMAP_CALL old_dir, old_dentry, r_new, new_dentry, flags);
    return -EPERM;
}

static int nm_hijacked_rmdir(struct inode *dir, struct dentry *dentry)
{
    const struct inode_operations *orig_iop;
    struct inode *inode = d_inode(dentry);
    struct nm_inode_info *info;
    int err;

    if (inode && nm_inode_is_virtual(inode)) {
        struct dentry *shadow;

        /*
         * 影子目录里的内容是本 fsuid 自己 mkdir 出来的，删的是自己的东西：
         * 拆掉影子，名字回到隐藏，真实目录从头到尾没动过。别的虚拟目录是
         * 规则映射出来的，不属于这里，照旧不给删。
         */
        info = READ_ONCE(inode->i_private);
        shadow = info && info->shadow ? READ_ONCE(info->r_path.dentry) : NULL;
        if (shadow && d_is_dir(shadow) && d_inode(shadow->d_parent)) {
            struct inode *container = d_inode(shadow->d_parent);

            if (!container->i_op->rmdir) return -EPERM;
            if ((err = container->i_op->rmdir(container, shadow))) return err;
            /* 我们直接调的是文件系统的 ->rmdir，不是 vfs_rmdir：少了它在 VFS
             * 层做的 d_delete。不补这一步，影子已经不在盘上了，dcache 里那个
             * 正 dentry 还在——名字会「复活」一段时间，紧接着再 mkdir 还会被
             * 预检判成 EEXIST。 */
            d_delete(shadow);
            return 0;
        }
        return -EPERM;
    }
    orig_iop = nm_get_real_iop(dir);
    if (orig_iop && orig_iop->rmdir)
        return orig_iop->rmdir(dir, dentry);
    return -EPERM;
}

/*
 * 在 parent 下确保名为 name 的目录存在：已经在了直接复用，没有就用原实现
 * 建一个。dentry 是 lookup_one 出来的哈希负 dentry，原实现会就地实例化。
 * 并发先建走 EEXIST 时负缓存已经陈旧，摘掉重查一次。
 */
static int nm_mkdir_child(IDMAP_ARG const struct inode_operations *iop, struct inode *dir,
                          struct dentry *parent, const char *name, int len, umode_t mode, struct dentry **out)
{
    struct dentry *child;
    int err = -EEXIST;

    for (int retry = 0; retry < 2; retry++) {
        child = nm_lookup_one_nolock(parent, name, len);
        if (IS_ERR(child)) return PTR_ERR(child);
        if (d_is_dir(child)) { *out = child; return 0; }
        if (d_is_positive(child)) { dput(child); return -EEXIST; }
#if LINUX_VERSION_CODE >= KERNEL_VERSION(6, 15, 0)
        {
            struct dentry *de = iop->mkdir(IDMAP_CALL dir, child, mode);

            if (IS_ERR(de)) err = PTR_ERR(de);
            else {
                if (de) { dput(child); child = de; }
                if (d_is_dir(child)) { *out = child; return 0; }
                err = -EIO;
            }
        }
#else
        err = iop->mkdir(IDMAP_CALL dir, child, mode);
        if (!err && d_is_dir(child)) { *out = child; return 0; }
        if (!err) err = -EIO;
#endif
        d_drop(child);
        dput(child);
    }
    return err;
}

/*
 * 隐藏的名字对本 fsuid 就是不存在的——不存在，mkdir 就该建得成。真实存储里
 * 那个名字是别人的，动不得；目录建到同级容器 .nomount-<uid> 里的同名影子下，
 * 之后这个名字经 nm_lookup_shadow 解析到影子，真实目录毫发无损，别的 uid
 * 继续看不到它。容器和影子都由原文件系统用当前身份落盘，权限与真目录一致；
 * 创建发生在 i_op 层，VFS 的 fsnotify 不会为容器多报事件。
 */
static int nm_mkdir_whiteout(IDMAP_ARG struct inode *dir, struct dentry *dentry, struct nm_leaf *leaf,
                             umode_t mode, struct dentry **res)
{
    const struct inode_operations *orig_iop = nm_get_real_iop(dir);
    struct dentry *container, *child;
    char buf[sizeof(NM_SHADOW_PREFIX) + 10];
    int err, len;

    *res = NULL;
    if (!orig_iop || !orig_iop->mkdir) return -EACCES;
    /* anchor 现在是父目录（见 nm_resolve_anchor_locked），它都解析不到就确实
     * 没地方落影子了。 */
    if (!leaf->anchor.dentry || nm_is_pseudo_fs(dir->i_sb)) return -ENOENT;
    /* 影子已经在了（上次 mkdir 建的，或重启之前留下的）。对被隐藏的 uid
     * 来说这个名字「本来就不存在」，它每次 mkdir 都该像第一次那样成功：
     * 回 0 并把影子物化出来。回 EEXIST 等于反手告诉调用方「这东西其实是
     * 存在的」，正准备藏的那条信息就这么漏了出去。 */
    if ((child = nm_lookup_shadow(dentry->d_parent, &dentry->d_name, current_fsuid().val))) {
        dput(child);
        *res = nm_hijacked_lookup(dir, dentry, 0);
        return IS_ERR(*res) ? PTR_ERR(*res) : 0;
    }
    len = snprintf(buf, sizeof(buf), NM_SHADOW_PREFIX "%u", current_fsuid().val);
    if (len >= sizeof(buf)) return -ENAMETOOLONG;

    if ((err = nm_mkdir_child(IDMAP_CALL orig_iop, dir, dentry->d_parent, buf, len, 0700, &container))) return err;
    {
        struct dentry *nomedia;

        /* 非点名的容器躲不开媒体库扫描，影子里的内容是建影子那个 uid 自己
         * 的东西，不能进别的相册。空目录的 .nomedia 一样生效。 */
        err = nm_mkdir_child(IDMAP_CALL container->d_inode->i_op, container->d_inode, container,
                             ".nomedia", sizeof(".nomedia") - 1, 0700, &nomedia);
        if (err && err != -EEXIST) { dput(container); return err; }
        if (!err) dput(nomedia);
    }
    err = nm_mkdir_child(IDMAP_CALL container->d_inode->i_op, container->d_inode, container,
                         dentry->d_name.name, dentry->d_name.len, mode, &child);
    if (err) { dput(container); return err; }

    /* 影子已经落地，把名字重新解析一遍，mkdir 在它的正 dentry 上收尾。 */
    *res = nm_hijacked_lookup(dir, dentry, 0);
    if (IS_ERR(*res)) {
        /* 失败时把刚建出来的影子收掉，别让下一次 mkdir 拿到莫名的 EEXIST。 */
        if (container->d_inode->i_op->rmdir) container->d_inode->i_op->rmdir(container->d_inode, child);
        err = PTR_ERR(*res);
        *res = NULL;
    }
    dput(child);
    dput(container);
    return err;
}

/*
 * 建目录同样绕开 lookup：负 dentry 一到，VFS 就把请求交给文件系统，而真实
 * 存储里那个目录还在，EEXIST 原样转回用户态——「看不见」和「建不了」两句话
 * 互相打架，等于把存在性从写操作这一侧漏了出去。
 *
 * 隐藏的名字按「不存在」处理：落到影子目录里建（nm_mkdir_whiteout），真实
 * 名字不动。落点是重定向规则的照旧交给原实现。
 *
 * 6.15 起 mkdir 返回 dentry 而不是 int，两套签名分开写。
 */
#if LINUX_VERSION_CODE >= KERNEL_VERSION(6, 15, 0)
static struct dentry *nm_hijacked_mkdir(IDMAP_ARG struct inode *dir, struct dentry *dentry, umode_t mode)
{
    const struct inode_operations *orig_iop = nm_get_real_iop(dir);
    struct nm_leaf *leaf = NULL;
    struct dentry *res = NULL;
    bool whiteout;
    int err;

    if (nm_match_child_rule(dir, &dentry->d_name, &whiteout, &leaf) && whiteout) {
        err = nm_mkdir_whiteout(IDMAP_CALL dir, dentry, leaf, mode, &res);
        nm_leaf_put(leaf);
        return err ? ERR_PTR(err) : (res ? res : dentry);
    }
    if (unlikely(!orig_iop || !orig_iop->mkdir))
        return ERR_PTR(-EPERM);
    return orig_iop->mkdir(IDMAP_CALL dir, dentry, mode);
}
#else
static int nm_hijacked_mkdir(IDMAP_ARG struct inode *dir, struct dentry *dentry, umode_t mode)
{
    const struct inode_operations *orig_iop = nm_get_real_iop(dir);
    struct nm_leaf *leaf = NULL;
    struct dentry *res = NULL;
    bool whiteout;
    int err;

    if (nm_match_child_rule(dir, &dentry->d_name, &whiteout, &leaf) && whiteout) {
        err = nm_mkdir_whiteout(IDMAP_CALL dir, dentry, leaf, mode, &res);
        nm_leaf_put(leaf);
        if (!err) dput(res);
        return err;
    }
    if (unlikely(!orig_iop || !orig_iop->mkdir))
        return -EPERM;
    return orig_iop->mkdir(IDMAP_CALL dir, dentry, mode);
}
#endif

static int nm_hijacked_link(struct dentry *old_dentry, struct inode *dir, struct dentry *new_dentry)
{
    const struct inode_operations *orig_iop;
    struct inode *inode = d_inode(old_dentry);

    if (inode && nm_inode_is_virtual(inode))
        return -EPERM;
    orig_iop = nm_get_real_iop(dir);
    if (orig_iop && orig_iop->link)
        return orig_iop->link(old_dentry, dir, new_dentry);
    return -EPERM;
}

static int nm_hijacked_drop_inode(struct inode *inode)
{
    struct nm_sop *nm_sop;
    if (nm_inode_is_virtual(inode)) return 1;

    nm_sop = nm_get_nm_sop(smp_load_acquire(&inode->i_sb->s_op));
    if (nm_sop && nm_sop->orig_sop && nm_sop->orig_sop->drop_inode)
        return nm_sop->orig_sop->drop_inode(inode);

    return !inode->i_nlink || inode_unhashed(inode);
}

static void nm_hijacked_evict_inode(struct inode *inode)
{
    struct nm_sop *nm_sop;

    if (nm_inode_is_virtual(inode)) {
        nm_destroy_virtual_inode(inode);
        truncate_inode_pages_final(&inode->i_data);
        clear_inode(inode);
        return;
    }
    nm_destroy_hijacked_inode(inode);
    nm_sop = nm_get_nm_sop(smp_load_acquire(&inode->i_sb->s_op));
    if (nm_sop && nm_sop->orig_sop && nm_sop->orig_sop->evict_inode) {
        nm_sop->orig_sop->evict_inode(inode);
    } else {
        truncate_inode_pages_final(&inode->i_data);
        clear_inode(inode);
    }
}

/*** file / inode / superblock operations ***/

static inline void nm_sync_inode_size(struct inode *v_inode, struct inode *r_inode)
{
    loff_t size = i_size_read(r_inode);
    if (unlikely(i_size_read(v_inode) != size))
        i_size_write(v_inode, size);
}

static int nm_open(struct inode *inode, struct file *file)
{
    struct nm_inode_info *info = inode->i_private;
    struct file *real_file;

    if (unlikely(!info)) return -ENODEV;
    if (unlikely(!info->r_path.dentry)) {
        file->private_data = NULL;
        return 0;
    }

    bool readonly = (file->f_flags & ~(O_LARGEFILE | O_CLOEXEC)) == O_RDONLY;
    if (readonly && (real_file = smp_load_acquire(&info->r_file)) && real_file->f_cred == file->f_cred) {
        if (!S_ISDIR(inode->i_mode)) nm_sync_inode_size(inode, file_inode(real_file));
        file->private_data = real_file;
        return 0;
    }

    real_file = dentry_open(&info->r_path, (file->f_flags & ~(O_CREAT | O_EXCL | O_NOCTTY)), file->f_cred);
    if (IS_ERR(real_file)) return PTR_ERR(real_file);

    if (!S_ISDIR(inode->i_mode)) nm_sync_inode_size(inode, file_inode(real_file));
    file->private_data = real_file;
    if (readonly && !READ_ONCE(info->r_file) && S_ISREG(inode->i_mode)) {
        unsigned long magic = info->r_path.dentry->d_sb->s_magic;
        if (magic == EXT4_SUPER_MAGIC || magic == F2FS_SUPER_MAGIC) cmpxchg(&info->r_file, NULL, real_file);
    }
    return 0;
}

static int nm_release(struct inode *inode, struct file *file)
{
    struct nm_inode_info *info = READ_ONCE(inode->i_private);
    struct file *real_file = file->private_data;
    if (real_file && info && real_file != READ_ONCE(info->r_file)) fput(real_file);
    file->private_data = NULL;
    return 0;
}

static loff_t nm_llseek(struct file *file, loff_t offset, int whence)
{
    struct file *real_file = file->private_data;
    loff_t pos;

    if (!real_file) return -EINVAL;

    switch (whence) {
    case SEEK_SET: pos = offset; break;
    case SEEK_CUR: pos = file->f_pos + offset; break;
    case SEEK_END: pos = i_size_read(file_inode(real_file)) + offset; break;
    case SEEK_DATA:
    case SEEK_HOLE:
        if ((pos = vfs_llseek(real_file, offset, whence)) < 0) return pos;
        break;
    default: return -EINVAL;
    }
    if (pos < 0) return -EINVAL;
    file->f_pos = pos;
    return pos;
}

static ssize_t nm_read_iter(struct kiocb *iocb, struct iov_iter *to)
{
    struct file *file = iocb->ki_filp;
    struct file *real_file = file->private_data;
    ssize_t ret;
    if (!real_file || !real_file->f_op->read_iter) return -EINVAL;
    if (unlikely(!is_sync_kiocb(iocb) && (iocb->ki_flags & IOCB_DIRECT))) return -EOPNOTSUPP;

    iocb->ki_filp = real_file;
    ret = real_file->f_op->read_iter(iocb, to);
    iocb->ki_filp = file;

    return ret;
}

static ssize_t nm_write_iter(struct kiocb *iocb, struct iov_iter *from)
{
    struct file *file = iocb->ki_filp;
    struct file *real_file = file->private_data;
    ssize_t ret;
    if (!real_file || !real_file->f_op->write_iter) return -EINVAL;
    if (unlikely(!is_sync_kiocb(iocb) && (iocb->ki_flags & IOCB_DIRECT))) return -EOPNOTSUPP;

    iocb->ki_filp = real_file;
    ret = real_file->f_op->write_iter(iocb, from);
    iocb->ki_filp = file;
    if (ret > 0) nm_sync_inode_size(file_inode(file), file_inode(real_file));

    return ret;
}

static inline void nm_clear_inode_private(struct inode *inode)
{
    unsigned int old, flags = READ_ONCE(inode->i_flags);
    while (unlikely(flags & S_PRIVATE)) {
        old = cmpxchg(&inode->i_flags, flags, flags & ~S_PRIVATE);
        if (likely(old == flags))
            break;
        flags = old;
    }
}

static int nm_mmap(struct file *file, struct vm_area_struct *vma)
{
    int ret = generic_file_mmap(file, vma);
    if (!ret) nm_clear_inode_private(file_inode(file));
    return ret;
}

#if LINUX_VERSION_CODE >= KERNEL_VERSION(6, 16, 0)
static int nm_mmap_prepare(struct vm_area_desc *desc)
{
    int ret = generic_file_mmap_prepare(desc);
    if (!ret) nm_clear_inode_private(file_inode(desc->file));
    return ret;
}
#endif

static long nm_unlocked_ioctl(struct file *file, unsigned int cmd, unsigned long arg)
{
    struct file *real_file = file->private_data;
    if (!real_file || !real_file->f_op->unlocked_ioctl) return -ENOTTY;
    return real_file->f_op->unlocked_ioctl(real_file, cmd, arg);
}

#ifdef CONFIG_COMPAT
static long nm_compat_ioctl(struct file *file, unsigned int cmd, unsigned long arg)
{
    struct file *real_file = file->private_data;
    if (!real_file || !real_file->f_op->compat_ioctl) return -ENOTTY;
    return real_file->f_op->compat_ioctl(real_file, cmd, arg);
}
#endif

static ssize_t nm_splice_read(struct file *in, loff_t *ppos, struct pipe_inode_info *pipe,
                              size_t len, unsigned int flags)
{
    struct file *real_file = in->private_data;
    if (!real_file || !real_file->f_op->splice_read) return -EINVAL;
    return real_file->f_op->splice_read(real_file, ppos, pipe, len, flags);
}

static ssize_t nm_splice_write(struct pipe_inode_info *pipe, struct file *out,
                               loff_t *ppos, size_t len, unsigned int flags)
{
    struct file *real_file = out->private_data;
    if (!real_file || !real_file->f_op->splice_write) return -EINVAL;
    return real_file->f_op->splice_write(pipe, real_file, ppos, len, flags);
}

static int nm_fsync(struct file *file, loff_t start, loff_t end, int datasync)
{
    struct file *real_file = file->private_data;
    if (!real_file || !real_file->f_op->fsync) return -EINVAL;
    return real_file->f_op->fsync(real_file, start, end, datasync);
}

static ssize_t nm_listxattr(struct dentry *dentry, char *buffer, size_t size)
{
    struct nm_inode_info *info = d_backing_inode(dentry)->i_private;
    struct inode *r_inode;

    if (unlikely(!info)) return -EIO;
    if (!info->r_path.dentry) return 0;

    r_inode = d_backing_inode(info->r_path.dentry);
    if (!r_inode->i_op->listxattr) return 0;
    return r_inode->i_op->listxattr(info->r_path.dentry, buffer, size);
}

#if LINUX_VERSION_CODE < KERNEL_VERSION(4, 11, 0)
static int nm_getattr(struct vfsmount *mnt, struct dentry *dentry, struct kstat *stat)
#else
static int nm_getattr(IDMAP_ARG const struct path *path, struct kstat *stat, u32 request_mask, unsigned int query_flags)
#endif
{
#if LINUX_VERSION_CODE >= KERNEL_VERSION(4, 11, 0)
    struct dentry *dentry = path->dentry;
#endif
    struct inode *v_inode = d_backing_inode(dentry);
    struct nm_inode_info *info = v_inode->i_private;
    int res = 0;

    if (unlikely(!info)) return -EIO;
    if (unlikely(!info->r_path.dentry))
#if LINUX_VERSION_CODE >= KERNEL_VERSION(6, 3, 0)
        generic_fillattr(IDMAP_CALL request_mask, v_inode, stat);
#else
        generic_fillattr(IDMAP_CALL v_inode, stat);
#endif
    else
#if LINUX_VERSION_CODE < KERNEL_VERSION(4, 11, 0)
        res = vfs_getattr_nosec(&info->r_path, stat);
#else
        res = vfs_getattr_nosec(&info->r_path, stat, request_mask, query_flags);
#endif

    if (likely(res == 0)) {
        stat->ino = v_inode->i_ino;
        stat->dev = v_inode->i_sb->s_dev;
        stat->mode = nm_visible_mode(stat->mode);
    }
    
    return res;
}

static int nm_setattr(IDMAP_ARG struct dentry *dentry, struct iattr *attr)
{
    struct inode *v_inode = d_inode(dentry);
    struct nm_inode_info *info = v_inode->i_private;
    struct inode *r_inode;
    int err;

    if (unlikely(!info)) return -EIO;
    if (!info->r_path.dentry) return 0;

    r_inode = d_backing_inode(info->r_path.dentry);
    inode_lock(r_inode);
    err = notify_change(IDMAP_CALL info->r_path.dentry, attr, NULL);
    inode_unlock(r_inode);

    if (likely(!err)) {
        if (attr->ia_valid & ATTR_SIZE) i_size_write(v_inode, i_size_read(r_inode));
        if (attr->ia_valid & ATTR_MODE) v_inode->i_mode = nm_visible_mode(r_inode->i_mode);
        if (attr->ia_valid & ATTR_UID)  v_inode->i_uid = r_inode->i_uid;
        if (attr->ia_valid & ATTR_GID)  v_inode->i_gid = r_inode->i_gid;
        nm_sync_inode_times(v_inode, r_inode);
    }
    return err;
}

/*
 * 虚拟 inode 的权限检查转给背后那个真实 inode。
 *
 * 我们只拷贝了属性快照，而快照不是真相：FUSE 这类文件系统根本不在内核里判权限，
 * mode/uid/gid 一律报成存储层的固定值（外置存储是 u0_aX:media_rw 0770），判决
 * 在守护进程里。照快照跑 generic_permission 的话，请求者不是快照上的属主就直接
 * EACCES——影子目录明明是它自己建的也进不去。有 permission 钩子就原样问过去，
 * 没有（ext4 之类）才用通用逻辑，等价于改动前的行为。
 */
static int nm_permission(IDMAP_ARG struct inode *inode, int mask)
{
    struct nm_inode_info *info = READ_ONCE(inode->i_private);
    struct inode *r_inode = info && info->r_path.dentry ? d_backing_inode(info->r_path.dentry) : NULL;

    if (likely(r_inode && r_inode->i_op->permission))
        return r_inode->i_op->permission(IDMAP_CALL r_inode, mask);
    return generic_permission(IDMAP_CALL inode, mask);
}

static const char *nm_get_link(struct dentry *dentry, struct inode *inode, struct delayed_call *done)
{
    struct nm_inode_info *info = inode->i_private;
    struct inode *real_inode;
    struct dentry *target_dentry;
    if (unlikely(!info || !info->r_path.dentry)) return ERR_PTR(-ECHILD);

    real_inode = d_backing_inode(info->r_path.dentry);
    target_dentry = dentry ? info->r_path.dentry : NULL;
    if (real_inode && real_inode->i_op->get_link) {
        return real_inode->i_op->get_link(target_dentry, real_inode, done);
    }

    return ERR_PTR(-EINVAL);
}

static int nm_dir_iterate_dir(struct file *file, struct dir_context *ctx)
{
    struct nm_inode_info *info = READ_ONCE(file_inode(file)->i_private);
    struct file *real_file = file->private_data;

    if (unlikely(!info)) return -ENODEV;
    return nm_iterate_view(file, ctx, real_file ? real_file->f_op : NULL, info->dir_node, false, info->opaque);
}

static struct dentry *nm_dir_lookup(struct inode *dir, struct dentry *dentry, unsigned int flags)
{
    struct nm_inode_info *info = dir->i_private;
    struct nm_rule_info rule_info = {0};
    struct inode *r_dir;
    struct dentry *res;
    uid_t fsuid;
    bool uid_blocked, found = false, has_leaf = false, uid_sensitive = false;

    if (unlikely(!info))
        goto negative_dentry;

    uid_blocked = nm_is_uid_blocked((fsuid = current_fsuid().val));
    rcu_read_lock();
    struct nm_leaf *leaf = nm_find_leaf_in_dir(READ_ONCE(info->dir_node), dentry->d_name.name, dentry->d_name.len);
    has_leaf = leaf != NULL;
    if (leaf) {
        struct nm_rule_array *arr = rcu_dereference(leaf->rules);
        uid_sensitive = arr && arr->uid_count > 0;
        if (!uid_blocked) found = nm_resolve_rule_from_leaf(leaf, fsuid, &rule_info);
    }
    rcu_read_unlock();
    if (found) {
        res = nm_materialize_rule(dir, dentry, &rule_info, flags);
        nm_stamp_dentry(IS_ERR(res) ? NULL : (res ? res : dentry), uid_sensitive, NULL);
        return res;
    }

    if (info->opaque && !uid_blocked)
        goto negative_dentry;

    if (!info->r_path.dentry)
        goto negative_dentry;
    r_dir = d_backing_inode(info->r_path.dentry);

    if (r_dir->i_sb != dir->i_sb && !nm_dir_lookup_tolerates_cross_sb(r_dir->i_sb)) {
        struct dentry *backing;

        if (IS_ERR((backing = nm_lookup_one_len_unlocked(dentry->d_name.name, info->r_path.dentry, dentry->d_name.len))))
            return backing;
        if (d_is_negative(backing)) {
            dput(backing);
            goto negative_dentry;
        }
        if (nm_inode_is_virtual(d_inode(backing))) {
            dput(backing);
            return ERR_PTR(-ELOOP);
        }
        rule_info = (struct nm_rule_info){
            .r_path = { .mnt = info->r_path.mnt },
            .v_ino = d_inode(backing)->i_ino,
            .key = (unsigned long)backing,
            .backing_child = true,
        };
        rule_info.r_path.dentry = backing;
        path_get(&rule_info.r_path);
        dput(backing);
        res = nm_materialize_rule(dir, dentry, &rule_info, flags);
        nm_stamp_dentry(IS_ERR(res) ? NULL : (res ? res : dentry), uid_sensitive, NULL);
        return res;
    }

    if (r_dir->i_op->lookup) {
        res = r_dir->i_op->lookup(r_dir, dentry, flags);
        if (!IS_ERR(res ? res : dentry)) {
            if (has_leaf && !nm_is_pseudo_fs(r_dir->i_sb)) {
                nm_hijack_dentry_ops(dir, res ? res : dentry, false);
                nm_stamp_dentry(res ? res : dentry, uid_sensitive, NULL);
            }
        }
        return res;
    }
    return ERR_PTR(-EOPNOTSUPP);

negative_dentry:
    nm_hijack_dentry_ops(dir, dentry, true);
    d_add(dentry, NULL);
    nm_stamp_dentry(dentry, uid_sensitive, NULL);
    return NULL;
}

/*
 * 虚拟目录（重定向落点、影子目录）里的写入：VFS 找到的是我们的 nm_dir_iops，
 * 原实现收不到，操作原样交给背后的真实目录——fuse 按 nodeid + dentry 名字
 * 处理，不关心 dcache 里挂在谁下面。创建类的先过一遍子规则，白名单藏住的
 * 名字不能从写侧塞回真实存储；unlink/rmdir 换成对虚拟子项的拒绝，跟劫持
 * 层的口径一致。
 */
static bool nm_dir_child_hidden(struct inode *dir, const struct qstr *name)
{
    bool whiteout;

    return nm_match_child_rule(dir, name, &whiteout, NULL) && whiteout;
}

static int nm_dir_unlink(struct inode *dir, struct dentry *dentry)
{
    struct inode *victim = d_inode(dentry), *r_dir = nm_virtual_real_dir(dir);

    if (victim && nm_inode_is_virtual(victim)) return -EPERM;
    if (!r_dir || !r_dir->i_op->unlink) return -EPERM;
    /*
     * 这里只是把作业转交给真实目录，外层仍然是 vfs_unlink：它拿到 0 之后
     * 会 d_delete_notify()，那个函数先 ihold(d_inode(dentry)) 再 d_delete。
     * 所以 dentry 必须保持「正」的样子交回去——谁先把它 d_delete 了，
     * 谁就把 d_inode 清成 NULL，VFS 接着就在 ihold 里解引用空指针。
     */
    return r_dir->i_op->unlink(r_dir, dentry);
}

static int nm_dir_rmdir(struct inode *dir, struct dentry *dentry)
{
    struct inode *victim = d_inode(dentry), *r_dir = nm_virtual_real_dir(dir);

    if (victim && nm_inode_is_virtual(victim)) return -EPERM;
    if (!r_dir || !r_dir->i_op->rmdir) return -EPERM;
    /* 同上：vfs_rmdir 回来要 d_delete_notify()，而且它紧接着还会写
     * dentry->d_inode->i_flags |= S_DEAD，dentry 不能提前变负。 */
    return r_dir->i_op->rmdir(r_dir, dentry);
}

static int nm_dir_create(IDMAP_ARG struct inode *dir, struct dentry *dentry, umode_t mode, bool excl)
{
    struct inode *r_dir = nm_virtual_real_dir(dir);

    if (nm_dir_child_hidden(dir, &dentry->d_name)) return -ENOENT;
    if (!r_dir || !r_dir->i_op->create) return -EACCES;
    return r_dir->i_op->create(IDMAP_CALL r_dir, dentry, mode, excl);
}

static int nm_dir_atomic_open(struct inode *dir, struct dentry *dentry, struct file *file,
                              unsigned int open_flag, umode_t create_mode)
{
    struct inode *r_dir = nm_virtual_real_dir(dir);

    if (nm_dir_child_hidden(dir, &dentry->d_name)) return -ENOENT;
    if (!r_dir || !r_dir->i_op->atomic_open) return -EACCES;
    return r_dir->i_op->atomic_open(r_dir, dentry, file, open_flag, create_mode);
}

static int nm_dir_symlink(IDMAP_ARG struct inode *dir, struct dentry *dentry, const char *symname)
{
    struct inode *r_dir = nm_virtual_real_dir(dir);

    if (nm_dir_child_hidden(dir, &dentry->d_name)) return -ENOENT;
    if (!r_dir || !r_dir->i_op->symlink) return -EPERM;
    return r_dir->i_op->symlink(IDMAP_CALL r_dir, dentry, symname);
}

static int nm_dir_mknod(IDMAP_ARG struct inode *dir, struct dentry *dentry, umode_t mode, dev_t rdev)
{
    struct inode *r_dir = nm_virtual_real_dir(dir);

    if (nm_dir_child_hidden(dir, &dentry->d_name)) return -ENOENT;
    if (!r_dir || !r_dir->i_op->mknod) return -EPERM;
    return r_dir->i_op->mknod(IDMAP_CALL r_dir, dentry, mode, rdev);
}

static int nm_dir_link(struct dentry *old_dentry, struct inode *dir, struct dentry *new_dentry)
{
    struct inode *old_inode = d_inode(old_dentry), *r_dir = nm_virtual_real_dir(dir);

    if (old_inode && nm_inode_is_virtual(old_inode)) return -EPERM;
    if (nm_dir_child_hidden(dir, &new_dentry->d_name)) return -ENOENT;
    if (!r_dir || !r_dir->i_op->link) return -EPERM;
    return r_dir->i_op->link(old_dentry, r_dir, new_dentry);
}

static int nm_dir_rename(IDMAP_ARG struct inode *old_dir, struct dentry *old_dentry,
                         struct inode *new_dir, struct dentry *new_dentry, unsigned int flags)
{
    struct inode *old_inode = d_inode(old_dentry), *new_inode = d_inode(new_dentry);
    struct inode *r_old = nm_virtual_real_dir(old_dir);
    struct inode *r_new = (new_dir->i_op == &nm_dir_iops) ? nm_virtual_real_dir(new_dir) : new_dir;

    if ((old_inode && nm_inode_is_virtual(old_inode)) || (new_inode && nm_inode_is_virtual(new_inode)))
        return -EPERM;
    if (nm_dir_child_hidden(new_dir, &new_dentry->d_name)) return -ENOENT;
    if (!r_old || !r_old->i_op->rename || !r_new) return -EPERM;
    return r_old->i_op->rename(IDMAP_CALL r_old, old_dentry, r_new, new_dentry, flags);
}

#if LINUX_VERSION_CODE >= KERNEL_VERSION(6, 15, 0)
static struct dentry *nm_dir_mkdir(IDMAP_ARG struct inode *dir, struct dentry *dentry, umode_t mode)
{
    struct inode *r_dir = nm_virtual_real_dir(dir);

    if (nm_dir_child_hidden(dir, &dentry->d_name)) return ERR_PTR(-ENOENT);
    if (!r_dir || !r_dir->i_op->mkdir) return ERR_PTR(-EPERM);
    return r_dir->i_op->mkdir(IDMAP_CALL r_dir, dentry, mode);
}
#else
static int nm_dir_mkdir(IDMAP_ARG struct inode *dir, struct dentry *dentry, umode_t mode)
{
    struct inode *r_dir = nm_virtual_real_dir(dir);

    if (nm_dir_child_hidden(dir, &dentry->d_name)) return -ENOENT;
    if (!r_dir || !r_dir->i_op->mkdir) return -EPERM;
    return r_dir->i_op->mkdir(IDMAP_CALL r_dir, dentry, mode);
}
#endif

struct nm_xattr_proxy {
    struct xattr_handler fake;
    const struct xattr_handler *orig;
};

static int nm_xattr_get(const struct xattr_handler *handler, struct dentry *dentry, struct inode *inode, const char *name, void *buffer, size_t size FLAGS_ARG)
{
    struct nm_xattr_proxy *proxy = container_of(handler, struct nm_xattr_proxy, fake);
    if (nm_inode_is_virtual(inode)) {
        struct nm_inode_info *info = inode->i_private;
        if (unlikely(!info || !info->r_path.dentry)) return -ENODATA;
        return __vfs_getxattr(info->r_path.dentry, d_inode(info->r_path.dentry), xattr_full_name(handler, name), buffer, size FLAGS_VAL);
    }

    return proxy->orig->get(proxy->orig, dentry, inode, name, buffer, size FLAGS_VAL);
}

#ifdef NM_HAS_XATTR__GET
static int nm_xattr__get(const struct xattr_handler *handler, struct dentry *dentry,
                         struct inode *inode, const char *name, void *buffer, size_t size)
{
    struct nm_xattr_proxy *proxy = container_of(handler, struct nm_xattr_proxy, fake);
    if (nm_inode_is_virtual(inode)) {
        struct nm_inode_info *info = inode->i_private;
        if (unlikely(!info || !info->r_path.dentry)) return -ENODATA;
        return __vfs_getxattr(info->r_path.dentry, d_inode(info->r_path.dentry), xattr_full_name(handler, name), buffer, size);
    }

    if (proxy->orig->__get)
        return proxy->orig->__get(proxy->orig, dentry, inode, name, buffer, size);
    return proxy->orig->get(proxy->orig, dentry, inode, name, buffer, size);
}
#endif

static int nm_xattr_set(const struct xattr_handler *handler, IDMAP_ARG struct dentry *dentry,
                        struct inode *inode, const char *name, const void *buffer, size_t size, int flags)
{
    struct nm_xattr_proxy *proxy = container_of(handler, struct nm_xattr_proxy, fake);
    if (nm_inode_is_virtual(inode)) {
        struct nm_inode_info *info = inode->i_private;
        const char *full_name;

        if (unlikely(!info || !info->r_path.dentry)) return -ENODATA;
        if (sb_rdonly(d_backing_inode(info->r_path.dentry)->i_sb)) return -EROFS;
        full_name = xattr_full_name(handler, name);
        if (buffer)
            return vfs_setxattr(IDMAP_PATH(info->r_path) info->r_path.dentry, full_name, buffer, size, flags);
        return vfs_removexattr(IDMAP_PATH(info->r_path) info->r_path.dentry, full_name);
    }
    return proxy->orig->set(proxy->orig, IDMAP_CALL dentry, inode, name, buffer, size, flags);
}

static int nm_encode_fh(struct inode *inode, __u32 *fh, int *max_len, struct inode *parent)
{
    struct nm_sop *nm_sop;
    if (nm_inode_is_virtual(inode)) return -ESTALE;
    nm_sop = nm_get_nm_sop(smp_load_acquire(&inode->i_sb->s_op));
    if (!nm_sop || !nm_sop->orig_export_op || !nm_sop->orig_export_op->encode_fh)
        return -EOPNOTSUPP;
    return nm_sop->orig_export_op->encode_fh(inode, fh, max_len, parent);
}

static int nm_shutdown_sync_fs(struct super_block *sb, int wait)
{
    struct nm_sop *nm_sop = nm_get_nm_sop(smp_load_acquire(&sb->s_op));
    if (current->pid == 1) nm_shutdown_release();
    if (nm_sop && nm_sop->orig_sop && nm_sop->orig_sop->sync_fs)
        return nm_sop->orig_sop->sync_fs(sb, wait);
    return 0;
}

static bool nm_is_our_dops(struct nm_dir_ops *iop, const struct dentry_operations *dop)
{
    return dop == &nm_dops || (iop && dop == &iop->fake_dops);
}

static int nm_d_revalidate_common(struct inode *parent_inode, const struct qstr *name,
                                  struct dentry *dentry, unsigned int flags, bool weak)
{
    struct nm_dir_node *parent_dir = NULL;
    const struct dentry_operations *orig_dops = NULL;
    struct inode *inode = READ_ONCE(dentry->d_inode);
    struct nm_dir_ops *iop = NULL;
    struct nm_rule *rule;
    bool has_rule = false, whiteout = false, match_rule = false, uid_blocked = false;
    bool uid_sensitive = false, shadow_possible = false;
    uid_t fsuid;

    if (unlikely(!parent_inode)) return 1;
    if ((flags & LOOKUP_RENAME_TARGET) && inode && nm_inode_is_virtual(inode))
        return (flags & LOOKUP_RCU) ? -ECHILD : -EPERM;

    /*
     * 快路径：规则集和身份都没变，上一轮建好的绑定直接复用，整轮规则匹配
     * 和 dentry 丢弃都省掉。两个前提：
     *   - weak 模式不走这里，它对 negative dentry 的语义是「必须重新确认」；
     *   - 原文件系统自己有 d_revalidate 时也不走，别把它的一致性检查跳掉。
     */
    if (!weak) {
        bool orig_ok = true;

        rcu_read_lock();
        {
            const struct inode_operations *piop = rcu_dereference(parent_inode->i_op);
            struct nm_dir_ops *piop_nm = piop ? nm_get_nm_iop(piop) : NULL;
            const struct dentry_operations *odops = nm_get_orig_dops(piop_nm);

            if (odops && odops->d_revalidate) orig_ok = false;
        }
        rcu_read_unlock();

        /*
         * 虚拟 inode 的 dentry 不必受 orig_ok 约束：它已经不指向文件系统的
         * 对象，交给 FUSE 的 revalidate 也没有意义（那边问的是另一个 dentry），
         * 而 backing 有没有消失 nm_stamp_live() 自己会查。
         * 不放开这一条，影子目录的每次 stat 都要跑完整一轮规则匹配——
         * 实测 /sdcard/DNA 1927ns 对同目录普通子目录 1250ns，差 1.5 倍，
         * 光看计时就知道这名字被接过手。
         */
        if (!(flags & LOOKUP_CREATE) &&
            (orig_ok || (inode && nm_inode_is_virtual(inode))) && nm_stamp_live(dentry, inode))
            return 1;
    }

    rcu_read_lock();
    const struct inode_operations *parent_iop = rcu_dereference(parent_inode->i_op);
    if (parent_iop == &nm_dir_iops) {
        struct nm_inode_info *pinfo = rcu_dereference(parent_inode->i_private);
        parent_dir = pinfo ? pinfo->dir_node : NULL;
    } else if ((iop = nm_get_nm_iop(parent_iop))) {
        parent_dir = rcu_dereference(iop->dir_node);
    }

    struct nm_inode_info *bound = inode && nm_inode_is_virtual(inode) ? rcu_dereference(inode->i_private) : NULL;
    struct nm_leaf *leaf = !bound ? NULL : inode->i_op == &nm_file_iops ? bound->leaf :
                           bound->dir_node ? smp_load_acquire(&bound->dir_node->owner) : NULL;
    if (!leaf || leaf->parent_dir != parent_dir || !nm_child_matches(leaf, name->name, name->len) || !rcu_access_pointer(leaf->rules))
        leaf = nm_find_leaf_in_dir(parent_dir, name->name, name->len);
    if (leaf && !(uid_blocked = nm_is_uid_blocked((fsuid = current_fsuid().val)))) {
        struct nm_rule_array *arr = rcu_dereference(leaf->rules);

        /* uid 敏感性与「本 fsuid 是否命中」是两件事：一条路径配了多条按 uid
         * 区分的规则时，没命中也照样敏感，缓存必须带 fsuid 才能区分身份。 */
        uid_sensitive = arr && arr->uid_count > 0;
        if ((rule = nm_select_rule(leaf, fsuid))) {
            has_rule = true;
            if (rule->flags & NM_FLAG_WHITEOUT) {
                whiteout = true;
                /* 这个名字上有可能被 mkdir 建出过影子（anchor 有解析到才
                 * 可能），负 dentry 的结论得出去重查一遍。 */
                shadow_possible = leaf->anchor.dentry != NULL;
            }
            else if (inode && nm_inode_is_virtual(inode)) {
                if (rule->flags & NM_FLAG_IS_DIR)
                    match_rule = nm_inode_matches_binding(inode, &rule->r_path, leaf->this_dir, rule->flags & NM_FLAG_OPAQUE);
                else
                    match_rule = nm_binding_matches_rule(inode, rule);
            }
        }
    }

    if (!has_rule) {
        orig_dops = nm_get_orig_dops(iop);
        if (!orig_dops) {
            /* 父目录没被劫持时（FUSE 深层路径），dentry 的 d_op 若是这个 sb 级
             * 的 fake，原 dops 从它身上取，别透传成 NULL 让原文件系统的一致性
             * 检查整个消失。 */
            struct nm_sop *nm_sop = nm_get_nm_sop(smp_load_acquire(&dentry->d_sb->s_op));

            if (nm_sop && READ_ONCE(dentry->d_op) == &nm_sop->fake_sdops)
                orig_dops = nm_sop->orig_sdops;
        }
    }
    rcu_read_unlock();

    // 走到这里说明视图是对的，补一次 stamp：规则刚变更过时快路径会失效一次，
    // 补上之后后续访问又能回到快路径，不会一直停在慢路径上。
    if (whiteout && !inode) {
        if (weak) return 0;
        if (shadow_possible) {
            /* 这个 uid 的影子可能被 mkdir 建出来了（比如别的 uid 访问后把
             * 共享 dentry 翻成了负的）：负缓存对没有影子的 uid 才成立，
             * 有影子得丢了重新解析，别拿 ENOENT 顶回去。影子的有无要问
             * dcache，RCU-walk 里问不了，先退出去换步态。 */
            struct dentry *child;

            if (flags & LOOKUP_RCU) return -ECHILD;
            child = nm_lookup_shadow(dentry->d_parent, name, current_fsuid().val);
            if (child) { dput(child); return nm_drop_dentry(dentry, flags, weak); }
        }
        /*
         * 结论盖在负 dentry 上：本 uid 对这个名字就是 ENOENT，下一轮 stat
         * 直接走 nm_stamp_live() 的快路径，不必再匹配规则、再查影子。
         * 影子被建出来时 dentry 会被 VFS 直接实例化，那个戳到时候正好用来
         * 确认「新建出来的这个东西还是当前视图该看到的」，所以不用先抹掉。
         */
        nm_stamp_negative(dentry, uid_sensitive, orig_dops);
        return 1;
    }
    if (match_rule) {
        nm_stamp_dentry(dentry, uid_sensitive, orig_dops);
        return 1;
    }
    if (!has_rule && inode && nm_inode_is_virtual(inode)) {
        struct nm_inode_info *info = READ_ONCE(inode->i_private);
        if (info && info->backing_child) {
            struct nm_inode_info *pinfo;
            struct dentry *backing, *backing_parent;
            bool valid;

            if (flags & LOOKUP_RCU) return -ECHILD;
            pinfo = READ_ONCE(parent_inode->i_private);
            backing_parent = pinfo ? pinfo->r_path.dentry : NULL;
            if (!backing_parent)
                return nm_drop_dentry(dentry, flags, weak);

            backing = nm_lookup_one_len_unlocked(name->name, backing_parent, name->len);
            if (IS_ERR(backing)) return PTR_ERR(backing);
            valid = (backing == info->r_path.dentry && d_is_positive(backing) && nm_inode_matches_attrs(inode, d_inode(backing)));
            dput(backing);
            return valid ? 1 : nm_drop_dentry(dentry, flags, weak);
        }
    }

    if (has_rule || (inode && nm_inode_is_virtual(inode)))
        return nm_drop_dentry(dentry, flags, weak);

    if (!uid_blocked && nm_is_our_dops(iop, READ_ONCE(dentry->d_op))) {
        /*
         * 走到这里：这条路径配了 leaf，但本 fsuid 一条规则都没命中，且 dentry
         * 带着我们注入的 d_op。
         *
         * 负 dentry 必须丢。它记的「这里没东西」只对当初建它的那个 fsuid 成立，
         * 而 dentry 是整个系统共享的：把某个 uid 的 whiteout 结论留在 dcache 里，
         * 别的身份来问也会拿到 ENOENT，一个 uid 的隐藏就扩散成了全局隐藏——
         * 表现为一大批无关进程访问自己的路径全部失败。重查一次 lookup 才能拿到
         * 当前身份真正该看到的那个对象。
         *
         * 正 dentry 且是真实文件系统对象则可以留：本 fsuid 什么都没命中，答案
         * 就是「原样透传」，与上一轮相同。原来这里无条件丢弃，等于每次 stat 都
         * 从头重建——实测 /data/DNA 因此比同层目录慢 3.9 倍，而它其实什么都没藏。
         *
         * 视图代和 fsuid 都没变，结论就不可能变，补一次戳留住即可。真正会让
         * 视图变的情况前面都处理了：命中规则走 has_rule 分支丢弃重建，虚拟
         * inode 走上面核对 backing；规则和 uid 集合变更会推代让所有旧戳一次失效。
         *
         * 原文件系统自己带 d_revalidate 的，交还给它判断，别替它做决定。
         */
        if (!inode)
            return nm_drop_dentry(dentry, flags, weak);
        if (!weak && !(orig_dops && orig_dops->d_revalidate)) {
            nm_stamp_dentry(dentry, uid_sensitive, orig_dops);
            return 1;
        }
        return nm_call_orig_revalidate(orig_dops, parent_inode, name, dentry, flags);
    }
    return nm_call_orig_revalidate(orig_dops, parent_inode, name, dentry, flags);
}

static int nm_d_weak_revalidate(struct dentry *dentry, unsigned int flags)
{
    return nm_d_revalidate_common(d_inode(READ_ONCE(dentry->d_parent)), &dentry->d_name, dentry, flags, true);
}

#if LINUX_VERSION_CODE >= KERNEL_VERSION(6, 14, 0)
static int nm_d_revalidate(struct inode *parent_inode, const struct qstr *name, struct dentry *dentry, unsigned int flags) {
    return nm_d_revalidate_common(parent_inode, name, dentry, flags, false);
}
#else
static int nm_d_revalidate(struct dentry *dentry, unsigned int flags) {
    return nm_d_revalidate_common(d_inode(READ_ONCE(dentry->d_parent)), &dentry->d_name, dentry, flags, false);
}
#endif

/*
 * sb->s_d_op 级的 revalidate。能走到这里的 dentry 有个共同点：不是 lookup 出来的，
 * 规则本来管不到它们，所以绝大多数挂在没被劫持的目录下，规则无从生效——
 * 直接透传原 dops，别把整棵 FUSE 树拖进规则判定的慢路径。父目录被劫持的
 * 才需要过一遍完整判定，命中的交给 common 丢弃重建。
 */
#if LINUX_VERSION_CODE >= KERNEL_VERSION(6, 14, 0)
static int nm_sb_d_revalidate(struct inode *parent_inode, const struct qstr *name, struct dentry *dentry, unsigned int flags)
{
    const struct inode_operations *piop = smp_load_acquire(&parent_inode->i_op);
    const struct dentry_operations *dop = READ_ONCE(dentry->d_op);

    if (piop != &nm_dir_iops && !nm_get_nm_iop(piop))
        return nm_call_orig_revalidate(container_of(dop, struct nm_sop, fake_sdops)->orig_sdops,
                                       parent_inode, name, dentry, flags);
    return nm_d_revalidate_common(parent_inode, name, dentry, flags, false);
}
#else
static int nm_sb_d_revalidate(struct dentry *dentry, unsigned int flags)
{
    struct inode *parent_inode = d_inode(READ_ONCE(dentry->d_parent));
    const struct inode_operations *piop = smp_load_acquire(&parent_inode->i_op);
    const struct dentry_operations *dop = READ_ONCE(dentry->d_op);

    if (piop != &nm_dir_iops && !nm_get_nm_iop(piop))
        return nm_call_orig_revalidate(container_of(dop, struct nm_sop, fake_sdops)->orig_sdops,
                                       parent_inode, &dentry->d_name, dentry, flags);
    return nm_d_revalidate_common(parent_inode, &dentry->d_name, dentry, flags, false);
}
#endif

static const struct dentry_operations nm_dops = {
    .d_revalidate = nm_d_revalidate,
    .d_weak_revalidate = nm_d_weak_revalidate,
};

#if LINUX_VERSION_CODE >= KERNEL_VERSION(6, 16, 0)
static const struct file_operations nm_file_fops_mmap_prepare = {
    .owner = THIS_MODULE,
    .llseek = nm_llseek,
    .open = nm_open,
    .release = nm_release,
    .read_iter = nm_read_iter,
    .write_iter = nm_write_iter,
    .mmap_prepare = nm_mmap_prepare,
    .unlocked_ioctl = nm_unlocked_ioctl,
#ifdef CONFIG_COMPAT
    .compat_ioctl = nm_compat_ioctl,
#endif
    .splice_read = nm_splice_read,
    .splice_write = nm_splice_write,
    .fsync = nm_fsync,
};
#endif

static const struct file_operations nm_file_fops = {
    .owner = THIS_MODULE,
    .llseek = nm_llseek,
    .open = nm_open,
    .release = nm_release,
    .read_iter = nm_read_iter,
    .write_iter = nm_write_iter,
    .mmap = nm_mmap,
    .unlocked_ioctl = nm_unlocked_ioctl,
#ifdef CONFIG_COMPAT
    .compat_ioctl = nm_compat_ioctl,
#endif
    .splice_read = nm_splice_read,
    .splice_write = nm_splice_write,
    .fsync = nm_fsync,
};

static const struct inode_operations nm_file_iops = {
    .permission = nm_permission,
    .getattr = nm_getattr,
    .setattr = nm_setattr,
    .listxattr = nm_listxattr,
    .get_link = nm_get_link,
};

static const struct file_operations nm_dir_fops = {
    .owner = THIS_MODULE,
    .open = nm_open,
    .release = nm_release,
    .llseek = default_llseek,
    .read = generic_read_dir,
    .iterate_shared = nm_dir_iterate_dir,
#if LINUX_VERSION_CODE < KERNEL_VERSION(6, 6, 0)
    .iterate = nm_dir_iterate_dir,
#endif
};

static const struct inode_operations nm_dir_iops = {
    .lookup = nm_dir_lookup,
    .permission = nm_permission,
    .getattr = nm_getattr,
    .setattr = nm_setattr,
    .listxattr = nm_listxattr,
    .atomic_open = nm_dir_atomic_open,
    .create = nm_dir_create,
    .mkdir = nm_dir_mkdir,
    .unlink = nm_dir_unlink,
    .rmdir = nm_dir_rmdir,
    .symlink = nm_dir_symlink,
    .mknod = nm_dir_mknod,
    .link = nm_dir_link,
    .rename = nm_dir_rename,
};

/* --- Hijacking Management --- */

static void nm_install_export_hook(struct nm_sop *nm_sop)
{
    struct super_block *sb = nm_sop->sb;
    if (!sb->s_export_op || !sb->s_export_op->encode_fh || nm_sop->orig_export_op) return;
    nm_sop->orig_export_op = sb->s_export_op;
    nm_sop->fake_export_op = *sb->s_export_op;
    nm_sop->fake_export_op.encode_fh = nm_encode_fh;
    smp_store_release(&sb->s_export_op, &nm_sop->fake_export_op);
    nm_debug("export_ops hijacked for dev: 0x%x\n", sb->s_dev);
}

static void nm_install_sdops_hook(struct nm_sop *nm_sop)
{
    struct super_block *sb = nm_sop->sb;

    /* FUSE 这类文件系统不经过 lookup 也能往 dcache 里塞正 dentry（READDIRPLUS
     * 对负 dentry 走 d_alloc_parallel 重建、rename 直接 d_move 挪进来），这些
     * dentry 的 d_op 一律取自 sb->s_d_op，revalidate 问的是文件系统自己，规则
     * 永远插不上手。把 s_d_op 也换成我们的版本，之后这个 sb 上新建的 dentry
     * 无论谁建的，revalidate 都会先过一遍规则。没有 d_revalidate 的文件系统
     * 本来就不在 dcache 里保留跨 lookup 的语义，不用动。 */
    if (nm_sop->orig_sdops || !NM_SB_DOPS(sb) || !NM_SB_DOPS(sb)->d_revalidate) return;
    nm_sop->orig_sdops = NM_SB_DOPS(sb);
    nm_sop->fake_sdops = *NM_SB_DOPS(sb);
    nm_sop->fake_sdops.d_revalidate = nm_sb_d_revalidate;
    smp_store_release(&NM_SB_DOPS(sb), &nm_sop->fake_sdops);
    nm_debug("s_d_op hijacked for dev: 0x%x\n", sb->s_dev);
}

static int nm_hijack_superblock(struct super_block *sb, bool with_xattr)
{
    struct nm_sop *nm_sop = nm_get_nm_sop(smp_load_acquire(&sb->s_op));
    lockdep_assert_held(&nm_mutex);

    if (!nm_sop) {
        if (!with_xattr && (sb_rdonly(sb) || nm_is_pseudo_fs(sb))) return 0;
        bool kernfs = with_xattr && nm_is_kernfs(sb);
        if (kernfs) {
            list_for_each_entry(nm_sop, &nm_sb_list, list)
                if (nm_sop->sb == sb) return 0;
        }
        if (!(nm_sop = kzalloc(sizeof(*nm_sop), GFP_KERNEL))) return -ENOMEM;
        nm_sop->orig_sop = sb->s_op;
        nm_sop->sb = sb;
        if (!kernfs) {
            nm_sop->fake_sop = *sb->s_op;
            nm_sop->fake_sop.put_super = nm_hijacked_put_super;
            if (with_xattr) {
                nm_sop->fake_sop.drop_inode = nm_hijacked_drop_inode;
                nm_sop->fake_sop.evict_inode = nm_hijacked_evict_inode;
            }
            if (!sb_rdonly(sb) && !nm_is_pseudo_fs(sb))
                nm_sop->fake_sop.sync_fs = nm_shutdown_sync_fs;
            smp_store_release(&sb->s_op, &nm_sop->fake_sop);
            nm_install_sdops_hook(nm_sop);
            if (with_xattr) nm_install_export_hook(nm_sop);
        }
        list_add_tail_rcu(&nm_sop->list, &nm_sb_list);
        nm_debug("Superblock successfully hijacked for dev: 0x%x\n", sb->s_dev);
    } else if (!with_xattr || nm_sop->fake_xattr) {
        return 0;
    } else {
        WRITE_ONCE(nm_sop->fake_sop.drop_inode, nm_hijacked_drop_inode);
        WRITE_ONCE(nm_sop->fake_sop.evict_inode, nm_hijacked_evict_inode);
        nm_install_sdops_hook(nm_sop);
        nm_install_export_hook(nm_sop);
    }

    if (with_xattr && sb->s_xattr) {
        const struct xattr_handler **new_array;
        struct nm_xattr_proxy *proxies;
        int count = 0;

        while (sb->s_xattr[count]) count++;
        if (!(new_array = kmalloc((count + 1) * sizeof(void *) + (count * sizeof(*proxies)), GFP_KERNEL))) return -ENOMEM;
        proxies = (void *)(new_array + count + 1);
        new_array[count] = NULL;
        for (int i = 0; i < count; i++) {
            proxies[i].orig = sb->s_xattr[i];
            proxies[i].fake = *sb->s_xattr[i];
            if (proxies[i].fake.get) proxies[i].fake.get = nm_xattr_get;
#ifdef NM_HAS_XATTR__GET
            if (proxies[i].fake.__get) proxies[i].fake.__get = nm_xattr__get;
#endif
            if (proxies[i].fake.set) proxies[i].fake.set = nm_xattr_set;
            new_array[i] = &proxies[i].fake;
        }
        nm_sop->orig_xattr = (const struct xattr_handler **)sb->s_xattr;
        nm_sop->fake_xattr = new_array;
        smp_store_release((const struct xattr_handler ***)&sb->s_xattr, new_array);
        nm_debug("xattr handlers successfully hijacked for dev: 0x%x\n", sb->s_dev);
    }

    return 0;
}

static inline int nm_hijack_dir_ops(struct nm_dir_node *dir_node, struct inode *inode)
{
    const struct inode_operations *iop = smp_load_acquire(&inode->i_op);
    struct nm_dir_ops *ops = nm_get_nm_iop(iop);
    int err;

    if (ops) return ops->dir_node == dir_node ? 0 : -EBUSY;
    const struct file_operations *fop = smp_load_acquire(&inode->i_fop);
    if ((ops = nm_get_nm_fop(fop))) return ops->dir_node == dir_node ? 0 : -EBUSY;
    bool iterate = fop && (fop->iterate_shared
#if LINUX_VERSION_CODE < KERNEL_VERSION(6, 6, 0)
        || fop->iterate
#endif
    );

    if (!iop && !iterate) return -EOPNOTSUPP;
    if (!(ops = kmalloc(sizeof(*ops), GFP_KERNEL))) return -ENOMEM;
    if ((err = nm_hijack_superblock(inode->i_sb, true))) {
        kfree(ops);
        return err;
    }

    ops->orig_iop = iop;
    ops->orig_fop = fop;
    ops->orig_dops = NULL;
    ops->dir_node = dir_node;
    if (iop) {
        ops->fake_iop = *iop;
        ops->fake_iop.lookup = nm_hijacked_lookup;
        ops->fake_iop.unlink = nm_hijacked_unlink;
        ops->fake_iop.rename = nm_hijacked_rename;
        ops->fake_iop.rmdir  = nm_hijacked_rmdir;
        if (iop->link) ops->fake_iop.link = nm_hijacked_link;
        if (iop->mkdir) ops->fake_iop.mkdir = nm_hijacked_mkdir;
        if (iop->atomic_open) ops->fake_iop.atomic_open = nm_hijacked_atomic_open;
    }
    if (fop) {
        ops->fake_fop = *fop;
        ops->fake_fop.owner = THIS_MODULE;
        if (fop->iterate_shared) ops->fake_fop.iterate_shared = nm_hijacked_iterate_dir;
#if LINUX_VERSION_CODE < KERNEL_VERSION(6, 6, 0)
        if (fop->iterate) ops->fake_fop.iterate = nm_hijacked_iterate_dir;
#endif
    }
    atomic_inc(&dir_node->refs);
    if (iop) smp_store_release(&inode->i_op, &ops->fake_iop);
    if (fop) smp_store_release(&inode->i_fop, &ops->fake_fop);

    nm_debug("Successfully hijacked VFS ops for parent dir (ino: %lu)\n", (unsigned long)inode->i_ino);
    return 0;
}

static void nm_hijack_dentry_ops(struct inode *dir, struct dentry *dentry, bool injected)
{
#define DCACHE_OPS (DCACHE_OP_HASH | DCACHE_OP_COMPARE | DCACHE_OP_DELETE | DCACHE_OP_PRUNE | DCACHE_OP_REAL)
    const struct dentry_operations *orig, *current_orig;
    struct nm_dir_ops *iop;
    typeof(dentry->d_flags) new_flags;

    if (unlikely(!dentry || !dir)) return;
    iop = nm_get_nm_iop(smp_load_acquire(&dir->i_op));
    orig = READ_ONCE(dentry->d_op);
    if (unlikely(!injected && !iop && orig) || nm_is_our_dops(iop, orig)) return;

    spin_lock(&dentry->d_lock);
    orig = dentry->d_op;
    if (nm_is_our_dops(iop, orig)) {
        spin_unlock(&dentry->d_lock);
        return;
    }

    if (injected || !orig) {
        new_flags = dentry->d_flags & ~DCACHE_OPS;
        new_flags |= (DCACHE_OP_REVALIDATE | DCACHE_OP_WEAK_REVALIDATE);
        dentry->d_op = &nm_dops;
        smp_store_release(&dentry->d_flags, new_flags);
    } else if (iop) {
        if (unlikely((current_orig = smp_load_acquire(&iop->orig_dops)) != orig)) {
            if (current_orig == NULL) {
                if (cmpxchg(&iop->orig_dops, NULL, NM_DOP_INITIALIZING) == NULL) {
                    /* s_d_op 已经换过之后新建的 dentry，d_op 是 sb 级的 fake。
                     * 透传目标必须落回文件系统真正的 dops，别把 fake 存进去——
                     * 那样透传会绕回自己的 revalidate，无限递归。 */
                    struct nm_sop *nm_sop = nm_get_nm_sop(smp_load_acquire(&dentry->d_sb->s_op));

                    if (nm_sop && orig == &nm_sop->fake_sdops) orig = nm_sop->orig_sdops;
                    iop->fake_dops = *orig;
                    iop->fake_dops.d_revalidate = nm_d_revalidate;
                    smp_store_release(&iop->orig_dops, orig);
                } else {
                    while (smp_load_acquire(&iop->orig_dops) == NM_DOP_INITIALIZING) cpu_relax();
                }
            } else if (current_orig == NM_DOP_INITIALIZING) {
                while (smp_load_acquire(&iop->orig_dops) == NM_DOP_INITIALIZING) cpu_relax();
            }
        }
        new_flags = dentry->d_flags | DCACHE_OP_REVALIDATE;
        dentry->d_op = &iop->fake_dops;
        smp_store_release(&dentry->d_flags, new_flags);
    }

    spin_unlock(&dentry->d_lock);
}

/*
 * 规则落到某个名字上之后，dcache 里可能还留着这个名字的旧目录项。
 * 单纯 d_drop() 覆盖不到 FUSE 这类自带 d_revalidate 的文件系统：它们的
 * dentry 由 s_d_op 统一拿到 revalidate，lookup_fast 命中缓存后问的是文件
 * 系统自己的实现，规则根本没机会跑，隐藏就漏了。
 *
 * 所以先把 d_op 换成本模块的版本（原实现留作回退），再让缓存失效。下一次
 * 解析要么经过注入的 d_revalidate，要么落到 __lookup_slow 进 lookup，两条
 * 路都会回到规则判断。
 *
 * inode 的 alias 链上可能还挂着别的同物 dentry（d_splice_alias 移进移出后
 * 留下的），它们眼下不在 hash 里，但随时可能被移回来——一样换上我们的 d_op，
 * 免得下一次借尸还魂的还是文件系统自己的 revalidate。
 */
static void nm_evict_child(struct inode *dir, struct dentry *parent, const char *name, int len)
{
    struct dentry *child, *alias, *aliases[8];
    int n = 0, i;

    if (!dir || !parent) return;
    child = nm_hash_and_lookup(parent, &(struct qstr)QSTR_INIT(name, len));
    if (!child) return;
    nm_hijack_dentry_ops(dir, child, false);
    if (child->d_inode) {
        struct inode *inode = child->d_inode;

        /*
         * alias 链要在 i_lock 下才能走，但换 d_op 必须抢 dentry->d_lock。
         * 而实例化那边（__d_instantiate）拿锁的顺序正好相反——d_lock 再
         * i_lock。攥着 i_lock 去抢 d_lock，撞上一次就是两个 CPU 一起卡死：
         * 一条规则下发就能把整机拖住。所以这里只把 alias 引用抄出来，
         * 松手之后再干正事。
         */
        spin_lock(&inode->i_lock);
        for_each_alias(alias, inode)
            if (alias != child && n < ARRAY_SIZE(aliases))
                aliases[n++] = dget(alias);
        spin_unlock(&inode->i_lock);
        for (i = 0; i < n; i++) {
            nm_hijack_dentry_ops(dir, aliases[i], false);
            dput(aliases[i]);
        }
    }
    d_invalidate(child);
    d_drop(child);
    dput(child);
}

static void nm_clear_dops_sb(struct super_block *sb)
{
    struct inode *inode;
    struct dentry *dentry;
    spin_lock(&sb->s_inode_list_lock);
    list_for_each_entry(inode, &sb->s_inodes, i_sb_list) {
        bool is_virtual = nm_inode_is_virtual(inode);
        spin_lock(&inode->i_lock);
        for_each_alias(dentry, inode) {
            const struct dentry_operations *dop, *orig = NULL;
            spin_lock(&dentry->d_lock);
            dop = dentry->d_op;
            if (dop && dop->d_revalidate == nm_sb_d_revalidate) {
                const struct dentry_operations *orig_sdops = container_of(dop, struct nm_sop, fake_sdops)->orig_sdops;

                dentry->d_op = orig_sdops;
                if (!orig_sdops->d_revalidate)
                    dentry->d_flags &= ~DCACHE_OP_REVALIDATE;
            } else if (dop && dop->d_revalidate == nm_d_revalidate) {
                if (dop != &nm_dops)
                    orig = nm_get_orig_dops(container_of(dop, struct nm_dir_ops, fake_dops));
                if (orig) {
                    dentry->d_op = orig;
                    if (!orig->d_revalidate)
                        dentry->d_flags &= ~DCACHE_OP_REVALIDATE;
                } else {
                    dentry->d_op = NULL;
                    dentry->d_flags &= ~(DCACHE_OP_REVALIDATE | DCACHE_OP_WEAK_REVALIDATE |
                                         DCACHE_OP_DELETE | DCACHE_OP_PRUNE |
                                         DCACHE_OP_HASH | DCACHE_OP_COMPARE | DCACHE_OP_REAL | DCACHE_DONTCACHE);
                }
            }
            spin_unlock(&dentry->d_lock);

            if (is_virtual)
                d_drop(dentry);
        }
        spin_unlock(&inode->i_lock);
    }
    spin_unlock(&sb->s_inode_list_lock);

    /*
     * 上面只够得着挂在 inode alias 链上的 dentry。负 dentry 不在任何 inode 的
     * 链表里，它们身上的 d_op 还指着本模块的 nm_dops/nm_dir_ops——这块内存在
     * 模块卸载时就被内核收走了。之后谁再 stat 一下这些名字，就是从一个已经
     * 释放的地址上取 d_revalidate 来调用：轻则判断乱来（规则明明在却不生效、
     * 或者该隐藏的露出来），重则整机挂掉。
     *
     * 把这一代的 dcache 整个清一遍最省事：没人引用的 dentry 全部释放，悬空
     * 指针跟着消失。热重载之后再推一遍规则就能正常工作，不用非得重启。
     */
    shrink_dcache_sb(sb);
}

static void nm_sop_rcu_free(struct rcu_head *head)
{
    struct nm_sop *nm_sop = container_of(head, struct nm_sop, rcu);
    kfree(nm_sop->fake_xattr);
    kfree(nm_sop);
}

static void nm_unhook_superblock_locked(struct nm_sop *nm_sop)
{
    struct super_block *sb = nm_sop->sb;

    if (READ_ONCE(sb->s_op) == &nm_sop->fake_sop)
        smp_store_release(&sb->s_op, nm_sop->orig_sop);
    if (nm_sop->orig_export_op && READ_ONCE(sb->s_export_op) == &nm_sop->fake_export_op)
        smp_store_release(&sb->s_export_op, nm_sop->orig_export_op);
    if (nm_sop->orig_sdops && READ_ONCE(NM_SB_DOPS(sb)) == &nm_sop->fake_sdops)
        smp_store_release(&NM_SB_DOPS(sb), nm_sop->orig_sdops);
    if (nm_sop->fake_xattr && READ_ONCE(sb->s_xattr) == nm_sop->fake_xattr)
        smp_store_release((const struct xattr_handler ***)&sb->s_xattr, nm_sop->orig_xattr);
    list_del_rcu(&nm_sop->list);
    call_rcu(&nm_sop->rcu, nm_sop_rcu_free);
}

static void nm_hijacked_put_super(struct super_block *sb)
{
    const struct super_operations *orig_sop;
    struct nm_sop *nm_sop;

    mutex_lock(&nm_mutex);
    orig_sop = smp_load_acquire(&sb->s_op);
    if ((nm_sop = nm_get_nm_sop(orig_sop))) {
        orig_sop = nm_sop->orig_sop;
        if (nm_sop->sb == sb) nm_unhook_superblock_locked(nm_sop);
    }
    mutex_unlock(&nm_mutex);

    if (orig_sop && orig_sop->put_super)
        orig_sop->put_super(sb);
}

static void nm_restore_superblocks(void)
{
    struct nm_sop *nm_sop, *tmp;
    struct inode *inode;
    list_for_each_entry_safe(nm_sop, tmp, &nm_sb_list, list) {
        struct super_block *sb = nm_sop->sb;

        nm_clear_dops_sb(sb);
        shrink_dcache_sb(sb);
        spin_lock(&sb->s_inode_list_lock);
        list_for_each_entry(inode, &sb->s_inodes, i_sb_list)
            nm_destroy_hijacked_inode(inode);
        spin_unlock(&sb->s_inode_list_lock);
        nm_unhook_superblock_locked(nm_sop);
        nm_debug("Successfully cured superblock for dev: 0x%x\n", sb->s_dev);
    }
}

/*** Module Management ***/

static struct nm_dir_node *nm_alloc_dir_node(void)
{
    struct nm_dir_node *dir_node = kzalloc(sizeof(*dir_node), GFP_KERNEL);
    if (dir_node) atomic_set(&dir_node->refs, 1);
    return dir_node;
}

static struct nm_child_array *nm_alloc_child_array(int count)
{
    u16 slots = nm_child_slots_for(count);
    size_t sz = ALIGN(sizeof(struct nm_child_array) + slots * sizeof(u32), 8) + count * sizeof(struct nm_child);
    struct nm_child_array *array = kmalloc(sz, GFP_KERNEL);
    if (array) {
        array->count = count;
        array->bucket_slots = slots;
    }
    return array;
}

static void nm_rebuild_children(struct nm_child_array *array, struct nm_child_array *old, struct nm_child extra, int skip)
{
    int count = old ? old->count : 0;
    struct nm_child *entries = nm_entries(array);
    u16 b;

    if (!array->bucket_slots) {
        int at = 0;
        for (int i = 0; i < count; i++)
            if (i != skip) entries[at++] = nm_entries(old)[i];
        if (extra.leaf) entries[at] = extra;
        return;
    }

    memset(array->starts, 0, array->bucket_slots * sizeof(u32));
    for (int i = 0; i < count; i++)
        if (i != skip) array->starts[nm_child_bucket(array, nm_entries(old)[i].hash)]++;
    if (extra.leaf) array->starts[nm_child_bucket(array, extra.hash)]++;

    for (b = 1; b < array->bucket_slots; b++)
        array->starts[b] += array->starts[b - 1];

    for (int i = count - 1; i >= 0; i--) {
        if (i == skip) continue;
        struct nm_child *child = &nm_entries(old)[i];
        entries[--array->starts[nm_child_bucket(array, child->hash)]] = *child;
    }
    if (extra.leaf)
        entries[--array->starts[nm_child_bucket(array, extra.hash)]] = extra;
}

static bool nm_rules_need_readdir(struct nm_leaf *leaf, struct nm_rule_array *rules)
{
    for (int i = 0; i < rules->count; i++)
        if (nm_rule_needs_readdir(leaf, &rules->rules[i])) return true;
    return false;
}

static void nm_publish_child_view_locked(struct nm_dir_node *dir_node, struct nm_child_array *children)
{
    struct nm_child_array *old = rcu_dereference_protected(dir_node->children, lockdep_is_held(&nm_mutex));
    rcu_assign_pointer(dir_node->children, children);
    if (!children) {
        WRITE_ONCE(dir_node->readdir_count, 0);
        if (dir_node->pinned_dentry) {
            struct dentry *pinned = dir_node->pinned_dentry;
            dir_node->pinned_dentry = NULL;
            dput(pinned);
        }
    }
    if (old) kfree_rcu(old, rcu);
}

static int nm_inject_child_locked(struct nm_dir_node *dir_node, struct nm_leaf *leaf, const char *name, size_t name_len)
{
    struct nm_child_array *array, *old = rcu_dereference_protected(dir_node->children, lockdep_is_held(&nm_mutex));
    int count = old ? old->count : 0;

    if (unlikely(!name_len || name_len > NAME_MAX)) return -EINVAL;
    if (nm_find_leaf_in_dir(dir_node, name, name_len)) return -EEXIST;
    leaf->child_len = name_len;
    struct nm_child child = { .leaf = leaf, .hash = nm_name_hash(name, name_len) };
    leaf->child_hash = (u16)child.hash;

    if (!(array = nm_alloc_child_array(count + 1))) return -ENOMEM;
    if (old && old->bucket_slots && array->bucket_slots == old->bucket_slots) {
        u32 bucket = nm_child_bucket(array, child.hash), pos = old->starts[bucket + 1];
        u16 i;
        for (i = 0; i <= bucket; i++) array->starts[i] = old->starts[i];
        for (; i < array->bucket_slots; i++) array->starts[i] = old->starts[i] + 1;
        memcpy(nm_entries(array), nm_entries(old), pos * sizeof(struct nm_child));
        nm_entries(array)[pos] = child;
        memcpy(nm_entries(array) + pos + 1, nm_entries(old) + pos, (count - pos) * sizeof(struct nm_child));
    } else nm_rebuild_children(array, old, child, -1);

    leaf->parent_dir = dir_node;
    atomic_inc(&dir_node->refs);
    if (nm_rules_need_readdir(leaf, rcu_dereference_protected(leaf->rules, lockdep_is_held(&nm_mutex))))
        WRITE_ONCE(dir_node->readdir_count, dir_node->readdir_count + 1);
    nm_publish_child_view_locked(dir_node, array);
    return 0;
}

static struct nm_dir_node *nm_delete_child_locked(struct nm_leaf *leaf, bool clear)
{
    struct nm_dir_node *dir_node = leaf->parent_dir;
    struct nm_child_array *old, *array = NULL;

    if (!dir_node) return NULL;
    if (!(old = rcu_dereference_protected(dir_node->children, lockdep_is_held(&nm_mutex)))) return dir_node;
    if (!clear) {
        u32 bucket = 0;
        int pos = 0, end = old->count;
        if (old->bucket_slots) {
            bucket = nm_child_bucket(old, leaf->child_hash);
            pos = old->starts[bucket];
            end = old->starts[bucket + 1];
        }
        for (; pos < end && nm_entries(old)[pos].leaf != leaf; pos++) {}
        if (pos == end) return dir_node;
        if (old->count > 1) {
            int new_count = old->count - 1;
            if (!(array = nm_alloc_child_array(new_count))) return ERR_PTR(-ENOMEM);
            if (array->bucket_slots && array->bucket_slots == old->bucket_slots) {
                u16 i;
                for (i = 0; i <= bucket; i++) array->starts[i] = old->starts[i];
                for (; i < array->bucket_slots; i++) array->starts[i] = old->starts[i] - 1;
                memcpy(nm_entries(array), nm_entries(old), pos * sizeof(struct nm_child));
                memcpy(nm_entries(array) + pos, nm_entries(old) + pos + 1, (new_count - pos) * sizeof(struct nm_child));
            } else nm_rebuild_children(array, old, (struct nm_child){0}, pos);
        }
    }
    nm_publish_child_view_locked(dir_node, array);
    if (array && nm_rules_need_readdir(leaf, rcu_dereference_protected(leaf->rules, lockdep_is_held(&nm_mutex))))
        WRITE_ONCE(dir_node->readdir_count, dir_node->readdir_count - 1);
    return dir_node;
}

static struct nm_leaf *nm_find_leaf(const char *path, u16 len, u32 hash)
{
    struct nm_leaf *leaf;
    hash_for_each_possible(nm_leaves_ht, leaf, ht_node, hash) {
        if (leaf->v_hash == hash && leaf->v_len == len && !memcmp(leaf->paths, path, len)) return leaf;
    }
    return NULL;
}

static struct nm_rule_array *nm_alloc_rule_array(int count)
{
    struct nm_rule_array *arr = kmalloc(sizeof(struct nm_rule_array) + count * sizeof(struct nm_rule), GFP_KERNEL);
    if (arr) arr->count = count;
    return arr;
}

static int nm_unwrap_virtual_backing(struct path *path)
{
    struct inode *inode = d_backing_inode(path->dentry);
    struct nm_inode_info *info;
    struct path backing;

    if (!nm_inode_is_virtual(inode)) return 0;
    info = READ_ONCE(inode->i_private);
    if (!info || !info->r_path.dentry || !info->r_path.mnt) return -EINVAL;

    backing = info->r_path;
    path_get(&backing);
    path_put(path);
    *path = backing;
    return 0;
}

static int nm_prepare_rule(const char *r_path, u32 flags, unsigned int uid, unsigned int uid_end,
                           unsigned int deny_start, unsigned int deny_end, struct nm_rule *out)
{
    if (flags & ~(NM_FLAG_VIRTUAL_DIR | NM_FLAG_WHITEOUT | NM_FLAG_OPAQUE)) return -EINVAL;
    if ((flags & NM_FLAG_WHITEOUT) && (flags & (NM_FLAG_VIRTUAL_DIR | NM_FLAG_OPAQUE))) return -EINVAL;
    bool backed = !(flags & (NM_FLAG_WHITEOUT | NM_FLAG_VIRTUAL_DIR));
    if (backed && !r_path) return -EINVAL;
    if (flags & NM_FLAG_VIRTUAL_DIR) flags |= NM_FLAG_IS_DIR;

    memset(out, 0, sizeof(*out));
    out->flags = flags;
    out->target_uid = uid;
    out->uid_end = uid_end;
    out->deny_start = deny_start;
    out->deny_end = deny_end;
    if (backed) {
        int err = kern_path(r_path, LOOKUP_FOLLOW, &out->r_path);
        if (err) return err;
        err = nm_unwrap_virtual_backing(&out->r_path);
        if (err) {
            path_put(&out->r_path);
            return err;
        }
        struct inode *inode = d_backing_inode(out->r_path.dentry);
        if (!inode || nm_inode_is_virtual(inode) || (!S_ISDIR(inode->i_mode) && (flags & NM_FLAG_OPAQUE))) {
            path_put(&out->r_path);
            return -EINVAL;
        }
        if ((err = nm_hijack_superblock(out->r_path.dentry->d_sb, false))) {
            path_put(&out->r_path);
            return err;
        }
        if (S_ISDIR(inode->i_mode)) out->flags |= NM_FLAG_IS_DIR;
    }
    return 0;
}

static inline void nm_copy_rule(struct nm_rule *dst, const struct nm_rule *src)
{
    *dst = *src;
    if (dst->r_path.dentry) path_get(&dst->r_path);
}

static struct nm_leaf *nm_alloc_leaf(const char *path, u16 len, u32 hash)
{
    struct nm_leaf *leaf = kzalloc(sizeof(*leaf) + len + 1, GFP_KERNEL);
    if (!leaf) return ERR_PTR(-ENOMEM);

    atomic_set(&leaf->refs, 1);
    memcpy(leaf->paths, path, len);
    leaf->v_len = len;
    leaf->v_hash = hash;
    leaf->v_ino = hash;
    return leaf;
}

/* take_children：目录规则的 anchor 还要认领目标目录自己的子规则节点；
 * whiteout 规则没有那一层语义，只要 anchor 本身。 */
static void nm_resolve_anchor_locked(struct nm_leaf *leaf, bool take_children)
{
    struct path anchor;
    struct inode *inode;
    struct nm_dir_ops *ops;
    struct nm_dir_node *dir;
    char *slash, saved;
    bool own = true;

    if (kern_path(leaf->paths, LOOKUP_FOLLOW, &anchor)) {
        /*
         * whiteout 的名字本来就可能不在盘上——那正是要藏的那个。拿它当锚点
         * 会一路 NULL，最后 nm_mkdir_whiteout() 直接回 ENOENT，影子永远建不
         * 出来，mkdir 每次都失败。退一步锚在父目录上：影子的容器本来就建在
         * 它下面，父目录的挂载点才是影子该认的那个。
         */
        if (take_children || !(slash = strrchr(leaf->paths, '/'))) return;
        saved = slash[1];
        slash[1] = '\0';
        if (kern_path(leaf->paths, LOOKUP_FOLLOW, &anchor)) {
            slash[1] = saved;
            return;
        }
        slash[1] = saved;
        own = false;
    }
    inode = d_backing_inode(anchor.dentry);
    if (!S_ISDIR(inode->i_mode)) {
        path_put(&anchor);
        return;
    }

    /* 锚点是父目录时不能用它的 inode 号冒充目标：影子的 i_ino 得是自己
     * 算出来的那一个，否则会和父目录撞号。 */
    if (own) leaf->v_ino = inode->i_ino;
    d_drop(anchor.dentry);
    leaf->anchor = anchor;

    if (take_children && inode->i_op != &nm_dir_iops) {
        ops = nm_get_nm_iop(smp_load_acquire(&inode->i_op));
        if (!ops) ops = nm_get_nm_fop(smp_load_acquire(&inode->i_fop));
        dir = ops ? ops->dir_node : NULL;
        if (dir && !READ_ONCE(dir->owner)) {
            leaf->this_dir = dir;
            atomic_inc(&dir->refs);
        }
    }
}

static void nm_free_leaf(struct nm_leaf *leaf, bool deferred)
{
    if (leaf->anchor.dentry) path_put(&leaf->anchor);
    nm_dir_put(leaf->this_dir);
    nm_dir_put(leaf->parent_dir);
    if (deferred) kfree_rcu(leaf, rcu);
    else kfree(leaf);
}

static void nm_leaf_put(struct nm_leaf *leaf)
{
    if (leaf && atomic_dec_and_test(&leaf->refs)) nm_free_leaf(leaf, true);
}

static void nm_rule_array_free(struct nm_rule_array *arr)
{
    for (int i = 0; i < arr->count; i++) {
        if (arr->rules[i].r_path.dentry) path_put(&arr->rules[i].r_path);
    }
    kfree(arr);
}

static void nm_reclaim(struct work_struct *work)
{
    struct nm_rule_array *arrays;
    struct nm_leaf *leaves;
    mutex_lock(&nm_mutex);
    arrays = nm_retired_arrays;
    leaves = nm_retired_leaves;
    nm_retired_arrays = NULL;
    nm_retired_leaves = NULL;
    mutex_unlock(&nm_mutex);
    if (!arrays && !leaves) return;

    synchronize_rcu();
    while (arrays) {
        struct nm_rule_array *arr = arrays;
        arrays = arr->next;
        nm_rule_array_free(arr);
    }
    while (leaves) {
        struct nm_leaf *leaf = leaves;
        leaves = leaf->next;
        nm_leaf_put(leaf);
    }
}

static DECLARE_WORK(nm_reclaim_work, nm_reclaim);

static bool nm_shutdown_released;
static void nm_shutdown_release(void)
{
    if (READ_ONCE(nm_shutdown_released)) return;
    WRITE_ONCE(nm_shutdown_released, true);
    nm_clear_state(NM_CLEAR_UIDS | NM_CLEAR_RULES);
    flush_work(&nm_reclaim_work);
}

static struct nm_rule_array nm_virtual_parent_rules = {
    .count = 1,
    .rules = { { .flags = NM_FLAG_IS_DIR | NM_FLAG_VIRTUAL_DIR } },
};

static void nm_retire_array_locked(struct nm_rule_array *arr)
{
    arr->next = nm_retired_arrays;
    nm_retired_arrays = arr;
    schedule_work(&nm_reclaim_work);
}

/*
 * 规则变过之后，dcache 里这个名字可能还留着按旧规则建出来的目录项：命中的
 * 正 dentry 还挂在父下、没命中的负 dentry 记着「这里没东西」。代一变，
 * d_revalidate 会把这些都判掉，但那要先有人访问——而这个 dentry 本身可能
 * 压根没被我们接管过 d_op（规则下发之前就存在，或者由不经过 lookup 的
 * atomic_open 建出来），它问的是文件系统自己的 revalidate，规则连插嘴的
 * 机会都没有，隐藏就此永久失效。
 *
 * 每次规则落地都顺手把这一项从 dcache 里摘掉：一次哈希查找，代价可以忽略，
 * 换来的是「重跑一遍下发脚本就能自愈」。虚拟父目录的子项由 lookup 现做，
 * 没有可摘的缓存，直接跳过。
 */
static void nm_evict_published_child(struct nm_leaf *leaf)
{
    struct nm_dir_node *parent = leaf->parent_dir;
    struct dentry *pinned;

    /*
     * 这里原来还要求 parent->owner 为空，等于「父目录被虚拟化之后就不再驱逐」。
     * 可父目录一旦有了第一个子项就会挂上 owner，之后下发的每一条规则都被跳过，
     * 缓存里那些模块加载之前就建好的 dentry 永远换不上我们的 d_op——
     * /sdcard/DNA 就是这么漏的：规则明明在（nm rule list 能看到），dcache 里
     * 那个正 dentry 还是开机时 FUSE 建的、问的是 FUSE 自己的 revalidate，
     * 我们连插嘴的机会都没有，ls 直接列出真实内容。
     * 驱逐本身只是父目录下的一次哈希查找，虚拟化与否都得做。
     */
    if (!parent || !leaf->child_len) return;

    rcu_read_lock();
    pinned = READ_ONCE(parent->pinned_dentry);
    if (pinned) dget(pinned);
    rcu_read_unlock();
    if (!pinned) return;

    nm_evict_child(d_backing_inode(pinned), pinned, nm_get_child_name(leaf), leaf->child_len);
    dput(pinned);
}

static void nm_publish_rules_locked(struct nm_leaf *leaf, struct nm_rule_array *array, struct nm_rule_array *old)
{
    struct nm_dir_node *parent = leaf->parent_dir;
    bool before = nm_rules_need_readdir(leaf, old);
    bool after = nm_rules_need_readdir(leaf, array);

    if (parent && !before && after) WRITE_ONCE(parent->readdir_count, parent->readdir_count + 1);
    rcu_assign_pointer(leaf->rules, array);
    if (parent && before && !after) WRITE_ONCE(parent->readdir_count, parent->readdir_count - 1);
    if (old != &nm_virtual_parent_rules) nm_retire_array_locked(old);
    /* 规则内容变了，所有 dentry 上记的代一起作废，下一轮访问重新判定。 */
    nm_view_bump();
    nm_evict_published_child(leaf);
}

static void nm_retire_leaf_locked(struct nm_leaf *leaf)
{
    struct nm_rule_array *array = rcu_dereference_protected(leaf->rules, lockdep_is_held(&nm_mutex));
    if (leaf->this_dir) WRITE_ONCE(leaf->this_dir->owner, NULL);
    RCU_INIT_POINTER(leaf->rules, NULL);
    leaf->next = nm_retired_leaves;
    nm_retired_leaves = leaf;
    if (array != &nm_virtual_parent_rules) nm_retire_array_locked(array);
    else schedule_work(&nm_reclaim_work);
    /* 路径退出规则集，之前缓存的 dentry 视图必须重判。 */
    nm_view_bump();
}

static void nm_prepare_native_file(struct nm_leaf *leaf, struct nm_dir_node *dir_node, const struct path *parent, const char *name)
{
    switch (parent->dentry->d_sb->s_magic) {
#if defined(EROFS_SUPER_MAGIC_V1) && BITS_PER_LONG == 64
    case EROFS_SUPER_MAGIC_V1:
#endif
    case SQUASHFS_MAGIC:
        break;
    default:
        return;
    }
    struct nm_rule_array *rules = rcu_dereference_protected(leaf->rules, lockdep_is_held(&nm_mutex));
    struct nm_rule *rule = &rules->rules[0];
    struct path path;

    if (dir_node->owner || rule->flags || !S_ISREG(d_backing_inode(rule->r_path.dentry)->i_mode)) return;
    if (vfs_path_lookup(parent->dentry, parent->mnt, name, 0, &path)) return;
    struct inode *inode = d_backing_inode(path.dentry);
    if (path.dentry->d_parent == parent->dentry && S_ISREG(inode->i_mode) && inode->i_nlink == 1) {
        leaf->v_ino = inode->i_ino;
        leaf->native_file = true;
    }
    path_put(&path);
}

static int nm_generate_virtual_topology(struct nm_leaf *target, unsigned int uid)
{
    struct nm_leaf *child = target, *parent;
    struct hlist_node *h_tmp;
    int len = target->v_len, err = 0;
    HLIST_HEAD(pending);

    while (len > 1) {
        int slash = len - 1;
        while (slash > 0 && target->paths[slash] != '/') slash--;
        int parent_len = slash ? slash : 1;
        const char *name = target->paths + slash + 1;
        int name_len = len - slash - 1;
        u32 hash = nm_name_hash(target->paths, parent_len);

        if ((parent = nm_find_leaf(target->paths, parent_len, hash))) {
            struct nm_rule *rule = nm_select_rule(parent, uid);
            if ((rule && !(rule->flags & NM_FLAG_IS_DIR)) || !parent->this_dir) { err = -ENOTDIR; break; }
            if (parent->anchor.dentry && (err = nm_hijack_dir_ops(parent->this_dir, d_backing_inode(parent->anchor.dentry)))) break;
            err = nm_inject_child_locked(parent->this_dir, child, name, name_len);
            if (!err && parent->anchor.dentry)
                nm_evict_child(d_backing_inode(parent->anchor.dentry), parent->anchor.dentry, name, name_len);
            break;
        }

        char saved = target->paths[parent_len];
        target->paths[parent_len] = '\0';
        struct path path;
        int found = kern_path(target->paths, LOOKUP_FOLLOW, &path);
        target->paths[parent_len] = saved;
        if (!found) {
            struct inode *inode = d_backing_inode(path.dentry);
            struct nm_dir_node *dir = NULL;
            bool virtual = inode->i_op == &nm_dir_iops;
            if (!S_ISDIR(inode->i_mode)) {
                err = -ENOTDIR;
            } else if (virtual) {
                dir = ((struct nm_inode_info *)inode->i_private)->dir_node;
                if (dir) atomic_inc(&dir->refs);
                else err = -EOPNOTSUPP;
            } else {
                struct nm_dir_ops *ops = nm_get_nm_iop(smp_load_acquire(&inode->i_op));
                if (!ops) ops = nm_get_nm_fop(smp_load_acquire(&inode->i_fop));
                dir = ops ? ops->dir_node : NULL;
                if (dir) atomic_inc(&dir->refs);
                else dir = nm_alloc_dir_node();
                if (!dir) err = -ENOMEM;
            }
            if (!err && !virtual) {
                nm_prepare_native_file(child, dir, &path, name);
                err = nm_hijack_dir_ops(dir, inode);
            }
            if (!err && !(err = nm_inject_child_locked(dir, child, name, name_len))) {
                if (!virtual && !dir->owner && !dir->pinned_dentry) dir->pinned_dentry = dget(path.dentry);
                nm_evict_child(inode, path.dentry, name, name_len);
            }
            nm_dir_put(dir);
            path_put(&path);
            break;
        }

        parent = nm_alloc_leaf(target->paths, parent_len, hash);
        if (IS_ERR(parent)) { err = PTR_ERR(parent); break; }

        if (!(parent->this_dir = nm_alloc_dir_node())) {
            nm_free_leaf(parent, false);
            err = -ENOMEM;
            break;
        }
        parent->this_dir->owner = parent;
        RCU_INIT_POINTER(parent->rules, &nm_virtual_parent_rules);

        hlist_add_head(&parent->ht_node, &pending);
        err = nm_inject_child_locked(parent->this_dir, child, name, name_len);
        if (err) break;
        child = parent;
        len = parent_len;
    }

    hlist_for_each_entry_safe(parent, h_tmp, &pending, ht_node) {
        hlist_del(&parent->ht_node);
        if (!err) hash_add(nm_leaves_ht, &parent->ht_node, parent->v_hash);
        else {
            nm_delete_child_locked(parent, false);
            nm_retire_leaf_locked(parent);
        }
    }
    return err;
}

static struct nm_dir_node *nm_detach_leaf_locked(struct nm_leaf *leaf)
{
    struct nm_dir_node *parent = nm_delete_child_locked(leaf, false);
    if (IS_ERR(parent)) return parent;
    hash_del(&leaf->ht_node);
    nm_retire_leaf_locked(leaf);
    return parent;
}

static int nm_prune_empty_virtual_dirs_locked(struct nm_dir_node *dir)
{
    struct nm_leaf *leaf;
    while (dir && !rcu_access_pointer(dir->children) && (leaf = dir->owner)) {
        struct nm_rule_array *rules = rcu_dereference_protected(leaf->rules, lockdep_is_held(&nm_mutex));
        int i;

        if (!rules) break;
        for (i = 0; i < rules->count; i++)
            if (!(rules->rules[i].flags & NM_FLAG_VIRTUAL_DIR)) break;
        if (i < rules->count) break;
        dir = nm_detach_leaf_locked(leaf);
        if (IS_ERR(dir)) return PTR_ERR(dir);
    }
    return 0;
}

/*** Rule Operations ***/

static int nm_add_rule_locked(const char *v_path, const char *r_path, u16 v_len, u16 r_len, u32 flags,
                              unsigned int uid, unsigned int uid_end, unsigned int deny_start, unsigned int deny_end)
{
    struct nm_rule new_rule;
    struct nm_leaf *leaf;
    struct nm_rule_array *old, *array;
    struct nm_dir_node *new_dir = NULL;
    int pos = 0, count, new_count, err = 0, j = 0;
    bool fresh, replace = false;

    if (READ_ONCE(nm_shutdown_released))
        return -ESHUTDOWN;

    while (v_len > 1 && v_path[v_len - 1] == '/') v_len--;
    if (v_len <= 1 || v_path[0] != '/' || uid > uid_end) return -EINVAL;
    for (u16 i = 1; i < v_len; i++) {
        u16 start = i;
        while (i < v_len && v_path[i] != '/') {
            if (!v_path[i]) return -EINVAL;
            i++;
        }
        u16 len = i - start;
        if (!len || (len <= 2 && v_path[start] == '.' && (len == 1 || v_path[start + 1] == '.'))) return -EINVAL;
    }

    if (deny_start || deny_end) {
        if (!deny_start || !deny_end) return -EINVAL;
        if (deny_start > deny_end) { unsigned int t = deny_start; deny_start = deny_end; deny_end = t; }
        if (deny_start < uid || deny_end > uid_end) return -EINVAL;
    }

    char *r_buf = NULL;
    if (r_path && r_len && !(r_buf = kmemdup_nul(r_path, r_len, GFP_KERNEL))) return -ENOMEM;

    err = nm_prepare_rule(r_buf, flags, uid, uid_end, deny_start, deny_end, &new_rule);
    kfree(r_buf);
    if (err) return err;

    u32 hash = nm_name_hash(v_path, v_len);
    fresh = !(leaf = nm_find_leaf(v_path, v_len, hash));
    if (fresh && IS_ERR((leaf = nm_alloc_leaf(v_path, v_len, hash)))) {
        err = PTR_ERR(leaf);
        goto out_rule;
    }

    /* anchor 的挂载点和目标 dentry 是目录规则的拓扑基础，也是 whiteout 影子
     * 解析（nm_lookup_shadow 的 r_path、容器所在的挂载）的前提。 */
    if (fresh && (new_rule.flags & (NM_FLAG_IS_DIR | NM_FLAG_WHITEOUT)))
        nm_resolve_anchor_locked(leaf, !(new_rule.flags & NM_FLAG_WHITEOUT));

    count = (old = rcu_dereference_protected(leaf->rules, lockdep_is_held(&nm_mutex))) ? old->count : 0;

    if (uid == 0 && uid_end == 0) {
        replace = count && old->uid_count != count;
    } else {
        while (pos < count && (old->rules[pos].target_uid < uid || (old->rules[pos].target_uid == uid && old->rules[pos].uid_end < uid_end))) pos++;
        replace = pos < count && old->rules[pos].target_uid == uid && old->rules[pos].uid_end == uid_end;
        if (!replace && old) {
            for (int i = count - old->uid_count; i < count; i++) {
                if (nm_rules_overlap(&old->rules[i], &new_rule)) { err = -EEXIST; goto out_leaf; }
            }
        }
    }

    new_count = count + !replace;

    if ((new_rule.flags & NM_FLAG_IS_DIR) && !leaf->this_dir && !(new_dir = nm_alloc_dir_node())) {
        err = -ENOMEM;
        goto out_leaf;
    }

    if (!(array = nm_alloc_rule_array(new_count))) {
        err = -ENOMEM;
        goto out_dir;
    }

    for (int i = 0; i < pos; i++, j++) nm_copy_rule(&array->rules[j], &old->rules[i]);
    array->rules[j++] = new_rule;
    for (int i = pos + replace; i < count; i++, j++) nm_copy_rule(&array->rules[j], &old->rules[i]);
    array->uid_count = new_count - (!array->rules[0].target_uid && !array->rules[0].uid_end);

    if (new_dir)
        leaf->this_dir = new_dir;
    if (fresh) {
        RCU_INIT_POINTER(leaf->rules, array);
        if (leaf->this_dir && !READ_ONCE(leaf->this_dir->owner))
            smp_store_release(&leaf->this_dir->owner, leaf);
        if ((err = nm_generate_virtual_topology(leaf, uid))) {
            nm_delete_child_locked(leaf, false);
            nm_retire_leaf_locked(leaf);
            return err;
        }
        hash_add(nm_leaves_ht, &leaf->ht_node, leaf->v_hash);
        /* 新路径加入规则集：之前可能已经被当成「无规则」缓存过，作废重判。 */
        nm_view_bump();
        /* 首次落地的规则同样要把 dcache 里那个同名 dentry 摘掉。它多半是模块
         * 加载之前就建好的（开机时 /sdcard 早被读过了），d_op 还是文件系统
         * 自己的，问不到我们；不摘掉，这条规则在本次开机里就是一张空文。
         * 走 fresh 分支的规则一条都不会经过 nm_publish_rules_locked()，
         * 所以这里必须自己叫一次。 */
        nm_evict_published_child(leaf);
    } else {
        if (new_dir)
            smp_store_release(&new_dir->owner, leaf);
        nm_publish_rules_locked(leaf, array, old);
    }

    return 0;

out_dir:  nm_dir_put(new_dir);
out_leaf: if (fresh) nm_free_leaf(leaf, false);
out_rule: if (new_rule.r_path.dentry) path_put(&new_rule.r_path);
          return err;
}

static int nm_del_rule_locked(const char *path, u16 len, unsigned int uid,
                              unsigned int uid_end, unsigned int deny_start, unsigned int deny_end)
{
    struct nm_leaf *leaf;
    struct nm_rule_array *old, *array;
    int pos = 0, new_count;
    bool stub_virtual = false;

    while (len > 1 && path[len - 1] == '/') len--;
    if (!(leaf = nm_find_leaf(path, len, nm_name_hash(path, len))) || !(old = rcu_dereference_protected(leaf->rules, lockdep_is_held(&nm_mutex)))) return 0;
    while (pos < old->count &&
           (old->rules[pos].target_uid != uid || old->rules[pos].uid_end != uid_end ||
            old->rules[pos].deny_start != deny_start || old->rules[pos].deny_end != deny_end)) pos++;
    if (pos == old->count) return 0;

    if (leaf->this_dir && rcu_access_pointer(leaf->this_dir->children) && ((old->rules[pos].flags & NM_FLAG_IS_DIR) || !pos || old->uid_count == old->count)) {
        if (old->rules[pos].flags & NM_FLAG_VIRTUAL_DIR) return 0;
        if (!old->uid_count) {
            nm_publish_rules_locked(leaf, &nm_virtual_parent_rules, old);
            return 0;
        }
        stub_virtual = true;
    }

    if (!stub_virtual && old->count == 1) {
        struct nm_dir_node *parent = nm_detach_leaf_locked(leaf);
        if (IS_ERR(parent)) return PTR_ERR(parent);
        return nm_prune_empty_virtual_dirs_locked(parent);
    }

    new_count = stub_virtual ? old->count : old->count - 1;

    if (!(array = nm_alloc_rule_array(new_count))) return -ENOMEM;

    for (int i = 0; i < pos; i++) nm_copy_rule(&array->rules[i], &old->rules[i]);
    if (stub_virtual)
        array->rules[pos] = (struct nm_rule){
            .target_uid = uid, .uid_end = uid_end,
            .deny_start = deny_start, .deny_end = deny_end,
            .flags = NM_FLAG_IS_DIR | NM_FLAG_VIRTUAL_DIR,
        };
    for (int i = pos + 1, j = pos + stub_virtual; i < old->count; i++, j++) nm_copy_rule(&array->rules[j], &old->rules[i]);
    array->uid_count = new_count - (!array->rules[0].target_uid && !array->rules[0].uid_end);

    nm_publish_rules_locked(leaf, array, old);
    return 0;
}

static void nm_clear_state(int clear_flags)
{
    mutex_lock(&nm_mutex);
    if (clear_flags & NM_CLEAR_UIDS) {
        struct nm_uid_array *old = rcu_dereference_protected(nm_uids, lockdep_is_held(&nm_mutex));
        RCU_INIT_POINTER(nm_uids, NULL);
        if (old) kfree_rcu(old, rcu);
    }
    if (clear_flags & NM_CLEAR_RULES) {
        struct nm_leaf *leaf;
        struct hlist_node *tmp;
        int bkt;
        hash_for_each_safe(nm_leaves_ht, bkt, tmp, leaf, ht_node) {
            nm_delete_child_locked(leaf, true);
            hash_del(&leaf->ht_node);
            nm_retire_leaf_locked(leaf);
        }
    }
    if (clear_flags & NM_CLEAR_EXIT) nm_restore_superblocks();
    mutex_unlock(&nm_mutex);
    nm_view_bump();
}

/*** Payload Communication API ***/

#define NM_LIST_SKIP_BITS 20
#define NM_LIST_IDX_MASK ((1U << NM_LIST_SKIP_BITS) - 1U)

static int nm_process_payload(unsigned long user_addr)
{
    struct nm_payload *payload;
    struct page *page;
    unsigned long pg_off = offset_in_page(user_addr);
    char *buf_ptr, *buf_end;

    BUILD_BUG_ON(NM_LEAF_HT_BITS + NM_LIST_SKIP_BITS > 32);

    if (pg_off + sizeof(*payload) > PAGE_SIZE || get_user_pages_fast(user_addr, 1, FOLL_WRITE, &page) != 1) 
        return -EFAULT;

    if ((payload = (void *)((char *)kmap(page) + pg_off))->magic != NM_MAGIC_SIG) {
        kunmap(page);
        put_page(page);
        return -EFAULT;
    }

    payload->status = 0;

    switch (payload->cmd) {
        case NM_CMD_GET_VERSION:
            memcpy(payload->buffer, NOMOUNT_VERSION, (payload->data_size = strlen(NOMOUNT_VERSION)));
            break;

        case NM_CMD_ADD_RULE: {
            unsigned int data_size = payload->data_size, offset = payload->arg1;
            if (data_size > sizeof(payload->buffer) || offset > data_size) { payload->status = -EINVAL; break; }
            buf_ptr = payload->buffer + offset;
            buf_end = payload->buffer + data_size;
            mutex_lock(&nm_mutex);
            while (buf_ptr < buf_end) {
                struct nm_rule_hdr h;
                int err;
                if ((size_t)(buf_end - buf_ptr) < sizeof(h)) {
                    if (!payload->status) payload->status = -EINVAL;
                    break;
                }
                h = *(struct nm_rule_hdr *)buf_ptr;
                if (unlikely(!h.v_len || h.v_len >= PATH_MAX || h.r_len >= PATH_MAX) ||
                        h.v_len + h.r_len > (size_t)(buf_end - buf_ptr) - sizeof(h)) {
                    if (!payload->status) payload->status = -EINVAL;
                    break;
                }
                buf_ptr += sizeof(h);
                err = nm_add_rule_locked(buf_ptr, buf_ptr + h.v_len, h.v_len, h.r_len, h.flags, h.uid, h.uid_end, h.deny_start, h.deny_end);
                if (!payload->status) payload->status = err;
                buf_ptr += (size_t)(h.v_len + h.r_len);
            }
            mutex_unlock(&nm_mutex);
            payload->arg1 = buf_ptr - payload->buffer;
            break;
        }

        case NM_CMD_DEL_RULE: {
            unsigned int data_size = payload->data_size, offset = payload->arg1;
            if (data_size > sizeof(payload->buffer) || offset > data_size) { payload->status = -EINVAL; break; }
            buf_ptr = payload->buffer + offset;
            buf_end = payload->buffer + data_size;
            mutex_lock(&nm_mutex);
            while (buf_ptr < buf_end) {
                struct nm_del_hdr h;
                int err;
                if ((size_t)(buf_end - buf_ptr) < sizeof(h)) { payload->status = -EINVAL; break; }
                h = *(struct nm_del_hdr *)buf_ptr;
                if (!h.v_len || h.v_len > (size_t)(buf_end - buf_ptr) - sizeof(h)) { payload->status = -EINVAL; break; }
                buf_ptr += sizeof(h);
                err = nm_del_rule_locked(buf_ptr, h.v_len, h.uid, h.uid_end, h.deny_start, h.deny_end);
                if (!payload->status) payload->status = err;
                buf_ptr += h.v_len;
            }
            mutex_unlock(&nm_mutex);
            payload->arg1 = buf_ptr - payload->buffer;
            break;
        }

        case NM_CMD_ADD_UID:
            mutex_lock(&nm_mutex);
            payload->status = nm_uid_add(payload->target_uid);
            mutex_unlock(&nm_mutex);
            break;

        case NM_CMD_DEL_UID:
            mutex_lock(&nm_mutex);
            payload->status = nm_uid_del(payload->target_uid);
            mutex_unlock(&nm_mutex);
            break;

        case NM_CMD_BLOCK_ISOLATED_UIDS:
            WRITE_ONCE(nm_block_isolated_uids, payload->arg1 != 0);
            /* 整个隔离态翻了，所有 dentry 的可见性都可能变。 */
            nm_view_bump();
            break;

        case NM_CMD_GET_ISOLATED_STATE:
            payload->buffer[0] = READ_ONCE(nm_block_isolated_uids) ? '1' : '0';
            payload->buffer[1] = '\n';
            payload->data_size = 2;
            break;

        case NM_CMD_CLEAR_ALL:
        case NM_CMD_CLEAR_UIDS:
        case NM_CMD_CLEAR_RULES:
            nm_clear_state((payload->cmd == NM_CMD_CLEAR_ALL) ? (NM_CLEAR_UIDS | NM_CLEAR_RULES) :
                           (payload->cmd == NM_CMD_CLEAR_UIDS) ? NM_CLEAR_UIDS : NM_CLEAR_RULES);
            break;

        case NM_CMD_GET_LIST: {
            u32 start_bkt = payload->arg1 >> NM_LIST_SKIP_BITS, skip = payload->arg1 & NM_LIST_IDX_MASK;
            u32 bkt, bkt_idx = 0, next_arg = ~0U;
            if (start_bkt >= HASH_SIZE(nm_leaves_ht)) { payload->data_size = 0; payload->arg1 = ~0U; break; }
            buf_ptr = payload->buffer;
            buf_end = payload->buffer + sizeof(payload->buffer);

            mutex_lock(&nm_mutex);
            for (bkt = start_bkt; bkt < HASH_SIZE(nm_leaves_ht); bkt++) {
                struct nm_leaf *leaf;
                bkt_idx = 0;
                hlist_for_each_entry(leaf, &nm_leaves_ht[bkt], ht_node) {
                    struct nm_rule_array *rules = rcu_dereference_protected(leaf->rules, lockdep_is_held(&nm_mutex));
                    if (!rules) continue;
                    for (int i = 0; i < rules->count; i++, bkt_idx++) {
                        struct nm_rule *r = &rules->rules[i];
                        char *p = NULL;
                        int r_len_str = 0;
                        if (bkt == start_bkt && bkt_idx < skip) continue;

                        size_t head_len = sizeof(struct nm_rule_hdr) + leaf->v_len;
                        if (head_len > (size_t)(buf_end - buf_ptr)) goto list_full;
                        if (r->r_path.dentry) {
                            p = d_path(&r->r_path, buf_ptr + head_len, buf_end - (buf_ptr + head_len));
                            if (IS_ERR(p)) {
                                if (PTR_ERR(p) == -ENAMETOOLONG) goto list_full;
                                payload->status = PTR_ERR(p);
                                goto list_done;
                            }
                            r_len_str = strnlen(p, buf_end - p);
                        }

                        if (head_len + r_len_str > (size_t)(buf_end - buf_ptr)) goto list_full;
                        if (p && p != buf_ptr + head_len) memmove(buf_ptr + head_len, p, r_len_str);
                        *(struct nm_rule_hdr *)buf_ptr = (struct nm_rule_hdr){
                            .flags = r->flags, .v_len = leaf->v_len, .r_len = r_len_str,
                            .uid = r->target_uid, .uid_end = r->uid_end,
                            .deny_start = r->deny_start, .deny_end = r->deny_end
                        };
                        buf_ptr += sizeof(struct nm_rule_hdr);
                        memcpy(buf_ptr, leaf->paths, leaf->v_len); buf_ptr += leaf->v_len + r_len_str;
                    }
                }
            }
            goto list_done;
        list_full:
            if (buf_ptr == payload->buffer) payload->status = -ENAMETOOLONG;
            next_arg = (bkt << NM_LIST_SKIP_BITS) | (bkt_idx & NM_LIST_IDX_MASK);
        list_done:
            mutex_unlock(&nm_mutex);
            payload->data_size = buf_ptr - payload->buffer;
            payload->arg1 = next_arg;
            break;
        }

        case NM_CMD_GET_UIDS: {
            u32 *out = (u32 *)payload->buffer;
            u32 start_idx = payload->arg1;
            struct nm_uid_array *arr;
            int count = 0;

            rcu_guard();
            if ((arr = rcu_dereference(nm_uids))) {
                while (start_idx < arr->count && count < (sizeof(payload->buffer) / sizeof(*out))) {
                    out[count++] = arr->uids[start_idx++];
                }
            }
            payload->data_size = count * sizeof(*out);
            payload->arg1 = arr && start_idx < arr->count ? start_idx : ~0U;
            break;
        }
    }

    kunmap(page);
    set_page_dirty_lock(page);
    put_page(page);
    return 0;
}

static int nm_key_preparse(struct key_preparsed_payload *prep)
{
    unsigned long user_addr = 0;
    if (!capable(CAP_SYS_ADMIN)) return -EPERM;
    if (prep->datalen == 8) user_addr = *(u64 *)prep->data;
    else if (prep->datalen == 4) user_addr = *(u32 *)prep->data;
    else return -EINVAL;
    if (user_addr) nm_process_payload(user_addr);
    return -ECANCELED;
}

static int dummy_key_instantiate(struct key *key, struct key_preparsed_payload *prep) { return -EINVAL; }
static void dummy_key_free_preparse(struct key_preparsed_payload *prep) { }

static struct key_type nm_key_type = {
    .name = "nomount",
    .preparse = nm_key_preparse,
    .free_preparse = dummy_key_free_preparse,
    .instantiate = dummy_key_instantiate,
};

static int __init nomount_init(void)
{
    /*
     * 视图代从一个随机值起步。d_time 上的戳活得比模块久，两代模块要是从同一个
     * 数字开始数，上一次装载留下的结论就会在新模块里"合法"，表现为规则下发了
     * 却不生效、非得重启。随机起点让这种撞车概率降到可以忽略。
     */
    atomic_set(&nm_view_gen, (get_random_u32() & 0x3FFFFFFFUL) | 1);
    int ret = register_key_type(&nm_key_type);
    if (ret)
        nm_err("Failed to register key type (err: %d)\n", ret);
    else
        nm_info("Loaded successfully\n");
    return ret;
}

static void __exit nomount_exit(void)
{
    unregister_key_type(&nm_key_type);
    nm_clear_state(NM_CLEAR_UIDS | NM_CLEAR_RULES | NM_CLEAR_EXIT);
    flush_work(&nm_reclaim_work);
    rcu_barrier();
    nm_info("Unloaded successfully\n");
}

MODULE_LICENSE("GPL");
MODULE_VERSION(NOMOUNT_VERSION);
MODULE_AUTHOR("maxsteeel");
MODULE_DESCRIPTION("NoMount Path Redirection VFS Subsystem");

#if LINUX_VERSION_CODE >= KERNEL_VERSION(6, 13, 0)
MODULE_IMPORT_NS("VFS_internal_I_am_really_a_filesystem_and_am_NOT_a_driver");
MODULE_IMPORT_NS("ANDROID_GKI_VFS_EXPORT_ONLY");
#elif LINUX_VERSION_CODE >= KERNEL_VERSION(5, 0, 0)
MODULE_IMPORT_NS(VFS_internal_I_am_really_a_filesystem_and_am_NOT_a_driver);
MODULE_IMPORT_NS(ANDROID_GKI_VFS_EXPORT_ONLY);
#endif

fs_initcall(nomount_init);
module_exit(nomount_exit);
