// certificate_gen.c -- certificate generator for the non-existence of Skolem sequences of
// quadruplets.
//
// It writes the certificates that the Lean checker `skCheckAll` (see
// Proofs/Mo99012Checker.lean) replays; the output for n = 8, 9, 16, 17 is in
// Proofs/Mo99012Certificates.lean.
// build: gcc -O2 -o certificate_gen certificate_gen.c      (needs unsigned __int128)
//
// usage: certificate_gen <n> <mode> <T> <Tg> <policy> [out.lean] [delta] [maxcand] [level] [C_K]
// The certificates in the repository were written with: <n> 1 5000 5000 6 <out.lean>
//   n      : order (4n + n < 127)
//   mode   : 0 = statistics only (to stderr), 1 = also write the Lean fragment to out.lean
//   T      : a subtree with at most T nodes below a node with more than T nodes is deferred
//            to a sub-theorem (the root states are never deferred)
//   Tg     : deferred subtrees are grouped until a group has at least Tg nodes; every group
//            becomes one theorem `skSub<n>_<g>`
//   policy : item selection rule: 0 = fewest options (ties: a number), 1 = numbers only,
//            2 = positions only, 6 = rollout: among the items with at most min+delta options
//            (at most maxcand of them) take the one whose subtree is cheapest for the Lean
//            checker when the rule of level-1 is used below it (level 0 = rule 0).
//            Defaults: delta 1, maxcand 8, level 1.
//
// The search is an exact cover search.  State: fr = bit mask of the free positions (4n bits),
// un = bit mask of the numbers not placed yet (bits 1..n).  At every node one item is chosen
// (a free position i -> symbol i, or an unplaced number k -> symbol 4n+k) and every option
// (k, p) covering the item is tried.  The order of the children is the order used by the Lean
// checker: bits are enumerated from the lowest to the highest.  The certificate is the list of
// the symbols of the nodes in depth-first order (symbol 127 = "this state is refuted in a
// sub-theorem"), packed in chunks of 32 symbols: chunk = sum sym_j * 128^j + 128^m.
// The checker does not trust the certificate: it enumerates the options itself.
//
// Mirror symmetry: the root states are "n placed at p0" for 2*p0 < n.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef unsigned long long u64;

static int n, N4, policy;

#define MAXNODES 60000000
static unsigned char *item;   // symbol of the node (preorder)
static int *sz;               // size of the subtree
static long long nnodes = 0;
static long long nposnodes = 0, posk = 0, nchildren = 0;

static inline int pc128(u128 x) { return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64)); }
static inline int lo128(u128 x) { u64 l = (u64)x; if (l) return __builtin_ctzll(l); return 64 + __builtin_ctzll((u64)(x >> 64)); }
static inline u128 Gk(u128 fr, int k) { return fr & (fr >> k) & (fr >> (2 * k)) & (fr >> (3 * k)); }
static inline u128 Pk(int k) { return (u128)1 | ((u128)1 << k) | ((u128)1 << (2 * k)) | ((u128)1 << (3 * k)); }

// cost model of the Lean checker (microseconds, measured roughly)
static double C_NODE = 100.0, C_CHILD = 60.0, C_K = 110.0;
static int delta = 1, maxcand = 8;

static void counts(u128 fr, unsigned un, int *cntPos, int *cntNum) {
    memset(cntPos, 0, sizeof(int) * 130);
    for (int k = 1; k <= n; k++) if (un >> k & 1) {
        u128 G = Gk(fr, k);
        cntNum[k] = pc128(G);
        while (G) { int p = lo128(G); G ^= (u128)1 << p; cntPos[p]++; cntPos[p + k]++; cntPos[p + 2 * k]++; cntPos[p + 3 * k]++; }
    }
}

// fewest options, ties -> number
static int greedy_item(u128 fr, unsigned un, const int *cntPos, const int *cntNum) {
    int bestNum = -1, bestNumC = 1 << 30;
    for (int k = n; k >= 1; k--) if (un >> k & 1) { if (cntNum[k] < bestNumC) { bestNumC = cntNum[k]; bestNum = k; } }
    int bestPos = -1, bestPosC = 1 << 30;
    for (int i = 0; i < N4; i++) if (fr >> i & 1) { if (cntPos[i] < bestPosC) { bestPosC = cntPos[i]; bestPos = i; } }
    if (bestNumC <= bestPosC) return N4 + bestNum; else return bestPos;
}

static double own_cost(int sym, unsigned un) {
    if (sym >= N4) return C_NODE;
    return C_NODE + C_K * __builtin_popcount(un);
}

// ---------- rollout policy with levels ----------
// level 0 is the rule "fewest options".  The rule of level L >= 1 evaluates every candidate
// item by the cost of its subtree when the rule of level L-1 is used below it, and takes the
// cheapest.  Subtree costs are kept in a hash table.
static int LEVEL = 1;
typedef struct { u128 fr; unsigned un; int lvl; double cost; } memo_t;
#define MEMO_BITS 22
static memo_t *memo;
static inline unsigned long long memo_hash(u128 fr, unsigned un, int lvl) {
    u64 h = (u64)fr * 0x9E3779B97F4A7C15ULL ^ (u64)(fr >> 64) * 0xC2B2AE3D27D4EB4FULL ^ ((u64)un << 8 | (u64)lvl) * 0x165667B19E3779F9ULL;
    h ^= h >> 29; h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 32;
    return h & ((1ULL << MEMO_BITS) - 1);
}

static double cost_level(u128 fr, unsigned un, int L);
static int choose_level(u128 fr, unsigned un, int L);

// cost of the subtree if the item sym is chosen here and the rule of level L is used below
static double cost_with(u128 fr, unsigned un, int sym, double bound, int L) {
    double c = own_cost(sym, un);
    if (sym >= N4) {
        int k = sym - N4;
        u128 G = Gk(fr, k);
        while (G && c < bound) { int p = lo128(G); G ^= (u128)1 << p; c += C_CHILD + cost_level(fr ^ (Pk(k) << p), un ^ (1u << k), L); }
    } else {
        int i = sym;
        for (int k = 1; k <= n && c < bound; k++) if (un >> k & 1) {
            u128 H = Gk(fr, k) & ((Pk(k) << i) >> (3 * k));
            while (H) { int p = lo128(H); H ^= (u128)1 << p; c += C_CHILD + cost_level(fr ^ (Pk(k) << p), un ^ (1u << k), L); }
        }
    }
    return c;
}

static double cost_level(u128 fr, unsigned un, int L) {
    memo_t *m = &memo[memo_hash(fr, un, L)];
    if (m->fr == fr && m->un == un && m->lvl == L) return m->cost;
    double c = cost_with(fr, un, choose_level(fr, un, L), 1e300, L);
    m = &memo[memo_hash(fr, un, L)];
    m->fr = fr; m->un = un; m->lvl = L; m->cost = c;
    return c;
}

static int choose_level(u128 fr, unsigned un, int L) {
    int cntPos[130]; int cntNum[40];
    counts(fr, un, cntPos, cntNum);
    int g = greedy_item(fr, un, cntPos, cntNum);
    int gc = g >= N4 ? cntNum[g - N4] : cntPos[g];
    if (gc == 0) {
        // a dead end: prefer a number with no option (cheaper to check)
        for (int k = 1; k <= n; k++) if ((un >> k & 1) && cntNum[k] == 0) return N4 + k;
        return g;
    }
    if (L == 0) return g;
    // candidates: the items with at most (minimum + delta) options, at most maxcand of them
    int cand[200], cc[200], nc = 0;
    for (int k = 1; k <= n; k++) if ((un >> k & 1) && cntNum[k] <= gc + delta) { cand[nc] = N4 + k; cc[nc++] = cntNum[k]; }
    for (int i = 0; i < N4; i++) if ((fr >> i & 1) && cntPos[i] <= gc + delta) { cand[nc] = i; cc[nc++] = cntPos[i]; }
    for (int a = 0; a < nc; a++) for (int b = a + 1; b < nc; b++) if (cc[b] < cc[a]) { int t = cc[a]; cc[a] = cc[b]; cc[b] = t; t = cand[a]; cand[a] = cand[b]; cand[b] = t; }
    if (nc > maxcand) nc = maxcand;
    double best = cost_with(fr, un, g, 1e300, L - 1); int bestSym = g;
    for (int a = 0; a < nc; a++) if (cand[a] != g) {
        double c = cost_with(fr, un, cand[a], best, L - 1);
        if (c < best) { best = c; bestSym = cand[a]; }
    }
    return bestSym;
}

// choose an item; returns the symbol
static int choose(u128 fr, unsigned un) {
    int cntPos[130]; int cntNum[40];
    if (policy == 6) return choose_level(fr, un, LEVEL);
    counts(fr, un, cntPos, cntNum);
    if (policy == 1) { int best = -1, bc = 1 << 30; for (int k = n; k >= 1; k--) if ((un >> k & 1) && cntNum[k] < bc) { bc = cntNum[k]; best = k; } return N4 + best; }
    if (policy == 2) { int best = -1, bc = 1 << 30; for (int i = 0; i < N4; i++) if ((fr >> i & 1) && cntPos[i] < bc) { bc = cntPos[i]; best = i; } return best; }
    return greedy_item(fr, un, cntPos, cntNum);
}

static double total_cost = 0;

static int build(u128 fr, unsigned un) {
    if (nnodes >= MAXNODES) { fprintf(stderr, "too many nodes\n"); exit(1); }
    long long me = nnodes++;
    int sym = choose(fr, un);
    total_cost += own_cost(sym, un);
    item[me] = (unsigned char)sym;
    int size = 1;
    if (sym >= N4) {
        int k = sym - N4;
        u128 G = Gk(fr, k);
        while (G) { int p = lo128(G); G ^= (u128)1 << p; nchildren++; size += build(fr ^ (Pk(k) << p), un ^ (1u << k)); }
    } else {
        int i = sym;
        nposnodes++;
        for (int k = 1; k <= n; k++) if (un >> k & 1) {
            posk++;
            u128 H = Gk(fr, k) & ((Pk(k) << i) >> (3 * k));
            while (H) { int p = lo128(H); H ^= (u128)1 << p; nchildren++; size += build(fr ^ (Pk(k) << p), un ^ (1u << k)); }
        }
    }
    sz[me] = size;
    return size;
}

// ---------- emission ----------
#define SYM_DEFER 127
#define CHUNK 32
typedef struct { unsigned char *s; long long len, cap; } stream;
static void push(stream *st, int sym) {
    if (st->len == st->cap) { st->cap = st->cap ? 2 * st->cap : 1024; st->s = realloc(st->s, st->cap); }
    st->s[st->len++] = (unsigned char)sym;
}
typedef struct { u128 fr; unsigned un; } key;
static key *defer_keys; static long long ndefer = 0, capdefer = 0;
static int *defer_group;
static stream top, *groups; static long long *group_nodes; static int ngroups = 0, capgroups = 0;
static long long T, Tg, Tmin = 1;
static long long cursor;

static void emit(u128 fr, unsigned un, stream *st, int in_top, long long parent_sz) {
    long long me = cursor;
    if (in_top && parent_sz > T && sz[me] <= T && sz[me] >= Tmin) {
        // defer this subtree
        push(st, SYM_DEFER);
        if (ngroups == 0 || group_nodes[ngroups - 1] >= Tg) {
            if (ngroups == capgroups) { capgroups = capgroups ? 2 * capgroups : 64; groups = realloc(groups, capgroups * sizeof(stream)); group_nodes = realloc(group_nodes, capgroups * sizeof(long long)); }
            memset(&groups[ngroups], 0, sizeof(stream)); group_nodes[ngroups] = 0; ngroups++;
        }
        if (ndefer == capdefer) { capdefer = capdefer ? 2 * capdefer : 1024; defer_keys = realloc(defer_keys, capdefer * sizeof(key)); defer_group = realloc(defer_group, capdefer * sizeof(int)); }
        defer_keys[ndefer].fr = fr; defer_keys[ndefer].un = un; defer_group[ndefer] = ngroups - 1; ndefer++;
        group_nodes[ngroups - 1] += sz[me];
        emit(fr, un, &groups[ngroups - 1], 0, 0);
        return;
    }
    cursor++;
    int sym = item[me];
    push(st, sym);
    if (sym >= N4) {
        int k = sym - N4;
        u128 G = Gk(fr, k);
        while (G) { int p = lo128(G); G ^= (u128)1 << p; emit(fr ^ (Pk(k) << p), un ^ (1u << k), st, in_top, sz[me]); }
    } else {
        int i = sym;
        for (int k = 1; k <= n; k++) if (un >> k & 1) {
            u128 H = Gk(fr, k) & ((Pk(k) << i) >> (3 * k));
            while (H) { int p = lo128(H); H ^= (u128)1 << p; emit(fr ^ (Pk(k) << p), un ^ (1u << k), st, in_top, sz[me]); }
        }
    }
}

static void print_hex128(FILE *f, u128 x) {
    u64 h = (u64)(x >> 64), l = (u64)x;
    if (h) fprintf(f, "0x%llx%016llx", h, l); else fprintf(f, "0x%llx", l);
}

// chunk value = sum sym_j * 128^j + 128^m, printed in hexadecimal
static void print_chunk(FILE *f, const unsigned char *s, int m) {
    int nbits = 7 * m + 1;
    static unsigned char bits[7 * CHUNK + 8];
    memset(bits, 0, sizeof(bits));
    for (int j = 0; j < m; j++) for (int b = 0; b < 7; b++) bits[7 * j + b] = (s[j] >> b) & 1;
    bits[7 * m] = 1;
    int nhex = (nbits + 3) / 4;
    fprintf(f, "0x");
    for (int h = nhex - 1; h >= 0; h--) {
        int v = bits[4 * h] | (bits[4 * h + 1] << 1) | (bits[4 * h + 2] << 2) | (bits[4 * h + 3] << 3);
        fputc("0123456789abcdef"[v], f);
    }
}

static void print_stream(FILE *f, const char *name, stream *st) {
    fprintf(f, "def %s : List ℕ := [", name);
    int col = 0;
    for (long long a = 0; a < st->len; a += CHUNK) {
        int m = (int)(st->len - a < CHUNK ? st->len - a : CHUNK);
        if (a) fputc(',', f);
        if (col++ % 1 == 0) fprintf(f, "\n  ");
        print_chunk(f, st->s + a, m);
    }
    fprintf(f, "]\n\n");
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: certificate_gen n mode T Tg policy [out] [delta] [maxcand] [level]\n"); return 1; }
    n = atoi(argv[1]); int mode = atoi(argv[2]); T = atoll(argv[3]); Tg = atoll(argv[4]); policy = atoi(argv[5]);
    if (argc >= 8) delta = atoi(argv[7]);
    if (argc >= 9) maxcand = atoi(argv[8]);
    if (argc >= 10) LEVEL = atoi(argv[9]);
    if (argc >= 11) C_K = atof(argv[10]);
    memo = calloc((size_t)1 << MEMO_BITS, sizeof(memo_t));
    for (size_t q = 0; q < ((size_t)1 << MEMO_BITS); q++) memo[q].lvl = -1;
    N4 = 4 * n;
    if (N4 + n >= 127) { fprintf(stderr, "n too large for 7-bit symbols\n"); return 1; }
    item = malloc(MAXNODES); sz = malloc(sizeof(int) * (size_t)MAXNODES);
    u128 full = (((u128)1) << N4) - 1; unsigned unfull = ((1u << n) - 1) << 1;
    int nroots = (n + 1) / 2;
    long long rootstart[64];
    for (int p0 = 0; p0 < nroots; p0++) { rootstart[p0] = nnodes; build(full ^ (Pk(n) << p0), unfull ^ (1u << n)); }
    fprintf(stderr, "n=%d policy=%d nodes=%lld (number items %lld, position items %lld, k-iterations in position items %lld, children %lld) estimated-seconds=%.1f\n",
            n, policy, nnodes, nnodes - nposnodes, nposnodes, posk, nchildren, (total_cost + C_CHILD * nchildren) * 1e-6);
    if (mode == 0) return 0;
    FILE *f = fopen(argv[6], "w");
    cursor = 0;
    for (int p0 = 0; p0 < nroots; p0++) { emit(full ^ (Pk(n) << p0), unfull ^ (1u << n), &top, 1, 0); }
    fprintf(stderr, "top stream %lld symbols, %lld deferred states in %d groups\n", top.len, ndefer, ngroups);
    char name[64];
    for (int g = 0; g < ngroups; g++) {
        fprintf(f, "/-- %lld search nodes. -/\n", group_nodes[g]);
        fprintf(f, "def skD%d_%d : List (ℕ × ℕ) := [", n, g);
        int first = 1;
        for (long long d = 0; d < ndefer; d++) if (defer_group[d] == g) {
            if (!first) fputc(',', f);
            first = 0;
            fprintf(f, "\n  ("); print_hex128(f, defer_keys[d].fr); fprintf(f, ", 0x%x)", defer_keys[d].un);
        }
        fprintf(f, "]\n\n");
        sprintf(name, "skC%d_%d", n, g);
        print_stream(f, name, &groups[g]);
        fprintf(f, "theorem skSub%d_%d : skCheckAll (4 * %d) [] (%d + 2) skD%d_%d 1 skC%d_%d = true := by\n  decide +kernel\n\n", n, g, n, n, n, g, n, g);
    }
    sprintf(name, "skC%d_top", n);
    print_stream(f, name, &top);
    fprintf(f, "/-- The lists of states refuted by the theorems above. -/\n");
    fprintf(f, "def skR%d : List (SkRefuted %d) := [", n, n);
    for (int g = 0; g < ngroups; g++)
        fprintf(f, "%s\n  ⟨skD%d_%d, skCheckAll_noExt %d _ _ _ skSub%d_%d⟩", g ? "," : "", n, g, n, n, g);
    fprintf(f, "]\n\n");
    fprintf(f, "theorem skTop%d :\n    skCheckAll (4 * %d) (skJoin skR%d) (%d + 2) (skRoots %d) 1 skC%d_top = true := by\n  decide +kernel\n\n", n, n, n, n, n, n);
    fclose(f);
    for (int g = 0; g < ngroups; g++) fprintf(stderr, "group %d: %lld nodes\n", g, group_nodes[g]);
    return 0;
}
