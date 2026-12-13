/* relay.c (Pandoro54): helper sizes on the line-nine tree.  Same label dynamics as work/neighbour-rays/mycheck.c
   (256-bit labels a + 3^k m, one shortcut step per bit, equal labels merge), but helper edges are kept as weighted
   edges instead of being pre-joined: helper f = X + Y m joins labels u = T(X,Y), v = T(9X-1,9Y) (mkinput.py).
   Weight of a helper on the node m = r mod 2^d: w = (X+Yr)/(A9+S9r) if dec, else Y/S9  (= sup of f/B there).
   Exact comparisons: doubles are used only when they differ by > 1e-9 relative, else 256-bit cross products.
   Modes:
     ./relay leaves LEAVESFILE              < (labels.txt edges.txt via argv)  per leaf: Kruskal min-max path + BFS path
     ./relay thresh NUM DEN STRICT CAP      tree search: a node is a leaf iff the arms join using helpers with w <= NUM/DEN
                                            (w < NUM/DEN if STRICT=1); env LEAVES=file writes leaves, MAXNODES aborts.
   Usage: ./relay labels.txt edges.txt MODE ...      cc -O2 -o relay relay.c */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <assert.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
typedef struct { u64 w[4]; int k; } Lab;
#define MAXD 48
static const u64 A9 = 83382330748690ull, S9 = 190210142896128ull;
static Lab *lev[MAXD + 1]; static int cnt[MAXD + 1]; static int *EU[MAXD + 1], *EV[MAXD + 1], ARM0[MAXD + 1], ARM1[MAXD + 1];
static int *mp; static u64 pw[330][4];
static int nl, ne, tsize, *tab, *tstamp, stamp;
static u128 *EX, *EY; static char *DEC;
static int *par;
static void add(u64 *a, const u64 *b) { u128 c = 0; for (int i = 0; i < 4; i++) { c += (u128)a[i] + b[i]; a[i] = (u64)c; c >>= 64; } assert(c == 0); }
static void step(u64 *a, int *k) {
  if (a[0] & 1) { u128 c = 1; for (int i = 0; i < 4; i++) { c += (u128)a[i] * 3; a[i] = (u64)c; c >>= 64; } assert(c == 0); (*k)++; }
  for (int i = 0; i < 3; i++) a[i] = (a[i] >> 1) | (a[i + 1] << 63);
  a[3] >>= 1;
}
static int find(int x) { while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; } return x; }
static void alloc_level(int d) { if (lev[d]) return; lev[d] = malloc((size_t)nl * sizeof(Lab)); EU[d] = malloc((size_t)ne * sizeof(int)); EV[d] = malloc((size_t)ne * sizeof(int)); assert(lev[d] && EU[d] && EV[d]); }
static void child(int d, int bit) {           /* level d -> level d+1 along bit */
  alloc_level(d + 1); stamp++; int m = 0; Lab *nx = lev[d + 1];
  for (int i = 0; i < cnt[d]; i++) {
    Lab y = lev[d][i];
    if (bit) add(y.w, pw[y.k]);
    step(y.w, &y.k); assert(y.k < 329);
    u64 h = y.w[0] * 0x9E3779B97F4A7C15ull ^ y.w[1] * 0xC2B2AE3D27D4EB4Full ^ y.w[2] * 0x165667B19E3779F9ull ^ y.w[3] ^ ((u64)y.k << 40);
    h ^= h >> 29; unsigned s = (unsigned)h & (tsize - 1);
    for (;; s = (s + 1) & (tsize - 1)) {
      if (tstamp[s] != stamp) { tstamp[s] = stamp; tab[s] = m; mp[i] = m; nx[m++] = y; break; }
      Lab *o = &nx[tab[s]];
      if (o->k == y.k && !memcmp(o->w, y.w, sizeof y.w)) { mp[i] = tab[s]; break; }
    }
  }
  cnt[d + 1] = m;
  for (int e = 0; e < ne; e++) { EU[d + 1][e] = mp[EU[d][e]]; EV[d + 1][e] = mp[EV[d][e]]; }
  ARM0[d + 1] = mp[ARM0[d]]; ARM1[d + 1] = mp[ARM1[d]];
}
/* exact fraction compare a/b vs c/d (all < 2^128): returns -1,0,1 */
static void mul(u128 a, u128 b, u64 *o) {
  u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64);
  u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
  u128 mid = (p00 >> 64) + (u64)p01 + (u64)p10;
  o[0] = (u64)p00; o[1] = (u64)mid;
  u128 hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + (u64)p11;
  o[2] = (u64)hi; o[3] = (u64)((hi >> 64) + (p11 >> 64));
}
static int fcmp(u128 a, u128 b, u128 c, u128 d) { u64 x[4], y[4]; mul(a, d, x); mul(c, b, y);
  for (int i = 3; i >= 0; i--) { if (x[i] != y[i]) return x[i] < y[i] ? -1 : 1; } return 0; }
static void val(int e, u64 r, u128 *num, u128 *den) {
  if (DEC[e]) { *num = EX[e] + EY[e] * (u128)r; *den = (u128)A9 + (u128)S9 * r; assert(*num >= EX[e]); }
  else { *num = EY[e]; *den = S9; }
}
typedef struct { double v; int e; } Key;
static u64 cur_r;
static int kcmp(const void *pa, const void *pb) {
  const Key *a = pa, *b = pb; double x = a->v, y = b->v, mx = x > y ? x : y;
  if (x < y - 1e-9 * mx) return -1; if (x > y + 1e-9 * mx) return 1;
  u128 n1, d1, n2, d2; val(a->e, cur_r, &n1, &d1); val(b->e, cur_r, &n2, &d2);
  int c = fcmp(n1, d1, n2, d2); if (c) return c; return a->e < b->e ? -1 : a->e > b->e;
}
static double dval(int e, u64 r) { u128 n, d; val(e, r, &n, &d); return (double)n / (double)d; }
static Key *keys; static int *adjh, *adjn, *adje, *bq, *bprev, *bpe;
/* BFS min-hop path arm0 -> arm1 at level d using edges keys[0..cnt) (by edge id list); prints helper ids */
static void bfs_path(int d, int *elist, int nel, FILE *o) {
  int m = cnt[d];
  for (int i = 0; i < m; i++) adjh[i] = -1;
  int na = 0;
  for (int t = 0; t < nel; t++) { int e = elist[t], u = EU[d][e], v = EV[d][e]; if (u == v) continue;
    adjn[na] = adjh[u]; adje[na] = e; bq[na] = v; adjh[u] = na++;
    adjn[na] = adjh[v]; adje[na] = e; bq[na] = u; adjh[v] = na++; }
  /* bq is reused as 'target' array for adjacency; use separate queue in bprev space */
  int *tgt = bq; static int *queue; static int qcap; if (qcap < m) { qcap = m; queue = realloc(queue, (size_t)m * sizeof(int)); }
  for (int i = 0; i < m; i++) bprev[i] = -2;
  int s = ARM0[d], g = ARM1[d], qh = 0, qt = 0; queue[qt++] = s; bprev[s] = -1;
  while (qh < qt && bprev[g] == -2) { int x = queue[qh++];
    for (int a = adjh[x]; a >= 0; a = adjn[a]) { int y = tgt[a]; if (bprev[y] != -2) continue; bprev[y] = x; bpe[y] = adje[a]; queue[qt++] = y; } }
  assert(bprev[g] != -2);
  for (int x = g; x != s; x = bprev[x]) fprintf(o, " %d", bpe[x]);
}
static int *elist;
static void eval_leaf(int d, u64 r, FILE *o) {
  fprintf(o, "%llu %d", (unsigned long long)r, d);
  if (ARM0[d] == ARM1[d]) { fprintf(o, " -1 |  |\n"); return; }
  int n = 0;
  for (int e = 0; e < ne; e++) if (EU[d][e] != EV[d][e]) { keys[n].e = e; keys[n].v = dval(e, r); n++; }
  cur_r = r; qsort(keys, n, sizeof(Key), kcmp);
  int m = cnt[d]; for (int i = 0; i < m; i++) par[i] = i;
  int pos = -1;
  for (int t = 0; t < n; t++) { int e = keys[t].e, a = find(EU[d][e]), b = find(EV[d][e]); if (a != b) par[a] = b;
    if (find(ARM0[d]) == find(ARM1[d])) { pos = t; break; } }
  assert(pos >= 0);
  /* edges tied (exactly equal weight) with the bottleneck may follow; they are not needed */
  fprintf(o, " %d |", keys[pos].e);
  for (int t = 0; t <= pos; t++) elist[t] = keys[t].e;
  bfs_path(d, elist, pos + 1, o);
  fprintf(o, " |");
  for (int t = 0; t < n; t++) elist[t] = keys[t].e;
  bfs_path(d, elist, n, o);
  fprintf(o, "\n");
}
/* leaves mode: trie */
static int (*trie)[2], ntrie, captrie; static char *full;
static int newnode(void) { if (ntrie == captrie) { captrie = captrie ? 2 * captrie : 1024; trie = realloc(trie, captrie * sizeof *trie); full = realloc(full, captrie); }
  trie[ntrie][0] = trie[ntrie][1] = -1; full[ntrie] = 0; return ntrie++; }
static u64 nleaf;
static void visit_leaves(int d, u64 r, int node) {
  if (full[node]) { eval_leaf(d, r, stdout); nleaf++; if (nleaf % 500 == 0) { fprintf(stderr, "leaves %llu\n", (unsigned long long)nleaf); fflush(stdout); } return; }
  for (int bit = 0; bit < 2; bit++) { int sub = trie[node][bit]; if (sub < 0) continue; child(d, bit); visit_leaves(d + 1, r | ((u64)bit << d), sub); }
}
/* thresh mode */
static u128 TN, TD; static int strict, cap; static u64 leaves, openn, nodes, maxnodes, hist[MAXD + 1]; static FILE *lf, *of;
static int joined_thresh(int d, u64 r) {
  if (ARM0[d] == ARM1[d]) return 1;
  int m = cnt[d]; for (int i = 0; i < m; i++) par[i] = i;
  double tv = (double)TN / (double)TD;
  for (int e = 0; e < ne; e++) { int u = EU[d][e], v = EV[d][e]; if (u == v) continue;
    double x = dval(e, r); int ok;
    if (x < tv * (1 - 1e-9)) ok = 1; else if (x > tv * (1 + 1e-9)) ok = 0;
    else { u128 nn, dd; val(e, r, &nn, &dd); int c = fcmp(nn, dd, TN, TD); ok = strict ? c < 0 : c <= 0; }
    if (!ok) continue;
    int a = find(u), b = find(v); if (a != b) par[a] = b; }
  return find(ARM0[d]) == find(ARM1[d]);
}
static void visit_thresh(int d, u64 r) {
  nodes++;
  if (maxnodes && nodes > maxnodes) { printf("ABORT nodes %llu leaves %llu open %llu at r %llu d %d\n", (unsigned long long)nodes, (unsigned long long)leaves, (unsigned long long)openn, (unsigned long long)r, d); exit(2); }
  if (joined_thresh(d, r)) { leaves++; hist[d]++; if (lf) fprintf(lf, "%llu %d\n", (unsigned long long)r, d); return; }
  if (d == cap) { openn++; if (of) fprintf(of, "%llu %d\n", (unsigned long long)r, d); return; }
  for (int bit = 0; bit < 2; bit++) { child(d, bit); visit_thresh(d + 1, r | ((u64)bit << d)); }
}
static u128 rd128(const char *s) { u128 x = 0; for (; *s; s++) { assert(*s >= '0' && *s <= '9'); u128 y = x * 10 + (*s - '0'); assert(y / 10 == x || x == 0); x = y; } return x; }
int main(int argc, char **argv) {
  assert(argc >= 4);
  memset(pw, 0, sizeof pw); pw[0][0] = 1;
  for (int i = 1; i < 330; i++) { u128 c = 0; for (int j = 0; j < 4; j++) { c += (u128)pw[i - 1][j] * 3; pw[i][j] = (u64)c; c >>= 64; } if (c) { for (int j = 0; j < 4; j++) pw[i][j] = ~0ull; } }
  FILE *f = fopen(argv[1], "r"); assert(f); assert(fscanf(f, "%d", &nl) == 1);
  FILE *g = fopen(argv[2], "r"); assert(g); assert(fscanf(g, "%d", &ne) == 1);
  alloc_level(0);
  static char buf[400], bx[400], by[400];
  for (int i = 0; i < nl; i++) { Lab y; memset(&y, 0, sizeof y); assert(fscanf(f, "%399s %d", buf, &y.k) == 2);
    for (char *p = buf; *p; p++) { u128 c = *p - '0'; for (int j = 0; j < 4; j++) { c += (u128)y.w[j] * 10; y.w[j] = (u64)c; c >>= 64; } assert(c == 0); }
    lev[0][i] = y; }
  cnt[0] = nl; ARM0[0] = 0; ARM1[0] = 1;
  EX = malloc(ne * sizeof(u128)); EY = malloc(ne * sizeof(u128)); DEC = malloc(ne);
  for (int e = 0; e < ne; e++) { int u, v, dc; assert(fscanf(g, "%d %d %399s %399s %d", &u, &v, bx, by, &dc) == 5);
    EU[0][e] = u; EV[0][e] = v; EX[e] = rd128(bx); EY[e] = rd128(by); DEC[e] = dc; }
  mp = malloc(nl * sizeof(int)); par = malloc(nl * sizeof(int));
  tsize = 16; while (tsize < 4 * nl) tsize *= 2; tab = malloc(tsize * sizeof(int)); tstamp = calloc(tsize, sizeof(int));
  keys = malloc(ne * sizeof(Key)); elist = malloc(ne * sizeof(int));
  adjh = malloc(nl * sizeof(int)); adjn = malloc(2 * ne * sizeof(int)); adje = malloc(2 * ne * sizeof(int)); bq = malloc(2 * ne * sizeof(int));
  bprev = malloc(nl * sizeof(int)); bpe = malloc(nl * sizeof(int));
  if (!strcmp(argv[3], "leaves")) {
    FILE *lv = fopen(argv[4], "r"); assert(lv); int root = newnode(); unsigned long long r; int b;
    while (fscanf(lv, "%llu %d", &r, &b) == 2) { int nd = root; for (int i = 0; i < b; i++) { int bit = (r >> i) & 1; if (trie[nd][bit] < 0) { int z = newnode(); trie[nd][bit] = z; } nd = trie[nd][bit]; } full[nd] = 1; }
    visit_leaves(0, 0, root); fprintf(stderr, "done leaves %llu\n", (unsigned long long)nleaf);
  } else {
    TN = rd128(argv[4]); TD = rd128(argv[5]); strict = atoi(argv[6]); cap = atoi(argv[7]); assert(cap <= MAXD);
    if (getenv("LEAVES")) lf = fopen(getenv("LEAVES"), "w");
    if (getenv("OPEN")) of = fopen(getenv("OPEN"), "w");
    if (getenv("MAXNODES")) maxnodes = strtoull(getenv("MAXNODES"), 0, 10);
    visit_thresh(0, 0);
    printf("thresh %s/%s strict %d cap %d: leaves %llu open %llu nodes %llu hist", argv[4], argv[5], strict, cap, (unsigned long long)leaves, (unsigned long long)openn, (unsigned long long)nodes);
    for (int i = 0; i <= cap; i++) if (hist[i]) printf(" %d:%llu", i, (unsigned long long)hist[i]);
    printf("\n");
  }
  return 0;
}
