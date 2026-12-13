/* single.c: single-helper certificates (the third disjunct of Row314CommonRank.Paid and Row314PaidCrossed.Crossed)
   on a buyer class, with the helper edges of a transported pool.  Cannoli3 (Opus 5.5), 12 Dec 2026.
   Built on the method of ../neighbour-rays/mycheck.c (own C, same affine vertex model x + 3^k m, same shortcut step),
   but NO helper edge is ever used for merging: groups are pure vertex coincidences (orbits that met).
   A class is a leaf when
     type M: the two arms (labels 0 = B', 1 = 9B'-1) are in one pure group (B' meets 9B'-1), or
     type S: some helper i has its f-end in arm 0's group and its (9f-1)-end in arm 1's group  (straight: Paid, 3rd disjunct), or
     type X: f-end in arm 1's group and (9f-1)-end in arm 0's group                              (crossed: PaidCrossed.Crossed).
   cc -O2 -o single single.c ;  ./single LIMIT [CLASSES] < pure.txt    (pure.txt from labels_hc.py with PURE=...)
   env LEAVES=file writes "residue depth type helper" per leaf.  MAXNODES=n aborts.
   Exact: 256-bit labels with overflow asserts.  A leaf at depth d is a statement about the class n = residue mod 2^d. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <assert.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
typedef struct { u64 w[4]; int k, c; } Lab;
#define MAXD 64
static Lab *lev[MAXD + 1]; static int cnt[MAXD + 1]; static int *rep[MAXD + 1];
static u64 pw[330][4];
static int limit, nlab, nh, *hx, *hy, *par, tsize, *tab, *tstamp, stamp;
static u64 leaves[3], mass[3], openn, nodes;
static int (*trie)[2], ntrie, captrie; static char *full;
static FILE *lf; static u64 maxnodes;
static void add(u64 *a, const u64 *b) { u128 c = 0; for (int i = 0; i < 4; i++) { c += (u128)a[i] + b[i]; a[i] = (u64)c; c >>= 64; } assert(c == 0); }
static void step(u64 *a, int *k) {
  if (a[0] & 1) { u128 c = 1; for (int i = 0; i < 4; i++) { c += (u128)a[i] * 3; a[i] = (u64)c; c >>= 64; } assert(c == 0); (*k)++; }
  for (int i = 0; i < 3; i++) a[i] = (a[i] >> 1) | (a[i + 1] << 63);
  a[3] >>= 1;
}
static int find(int x) { while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; } return x; }
static int newnode(void) { if (ntrie == captrie) { captrie = captrie ? 2 * captrie : 1024; trie = realloc(trie, captrie * sizeof *trie); full = realloc(full, captrie); }
  trie[ntrie][0] = trie[ntrie][1] = -1; full[ntrie] = 0; return ntrie++; }
/* returns leaf type 0 (M), 1 (S), 2 (X) or -1; *who = helper */
static int certified(int *R, int *who) {
  int a0 = R[0], a1 = R[1]; *who = -1;
  if (a0 == a1) return 0;
  for (int i = 0; i < nh; i++) {
    int rx = R[hx[i]], ry = R[hy[i]];
    if (rx == a0 && ry == a1) { *who = i; return 1; }
    if (rx == a1 && ry == a0) { *who = i; return 2; }
  }
  return -1;
}
static void visit(int d, u64 res, int node) {
  nodes++;
  if (maxnodes && nodes > maxnodes) { printf("ABORT node budget at depth %d\n", d); exit(2); }
  int who, t = certified(rep[d], &who);
  if (t >= 0) { leaves[t]++; mass[t] += 1ull << (limit - d); if (lf) fprintf(lf, "%llu %d %c %d\n", (unsigned long long)res, d, "MSX"[t], who); return; }
  if (d == limit) { openn++; return; }
  for (int bit = 0; bit < 2; bit++) {
    int sub = node;
    if (node >= 0 && !full[node]) { sub = trie[node][bit]; if (sub < 0) continue; }
    for (int i = 0; i < nlab; i++) par[i] = i;
    stamp++; int m = 0; Lab *nx = lev[d + 1];
    for (int i = 0; i < cnt[d]; i++) {
      Lab y = lev[d][i];
      if (bit) add(y.w, pw[y.k]);
      step(y.w, &y.k); assert(y.k < 329);
      u64 h = y.w[0] * 0x9E3779B97F4A7C15ull ^ y.w[1] * 0xC2B2AE3D27D4EB4Full ^ y.w[2] * 0x165667B19E3779F9ull ^ y.w[3] ^ ((u64)y.k << 40);
      h ^= h >> 29; unsigned s = (unsigned)h & (tsize - 1);
      for (;; s = (s + 1) & (tsize - 1)) {
        if (tstamp[s] != stamp) { tstamp[s] = stamp; tab[s] = m; nx[m++] = y; break; }
        Lab *o = &nx[tab[s]];
        if (o->k == y.k && !memcmp(o->w, y.w, sizeof y.w)) { int a = find(o->c), b = find(y.c); if (a != b) par[a] = b; break; }
      }
    }
    for (int i = 0; i < m; i++) nx[i].c = find(nx[i].c);
    for (int i = 0; i < nlab; i++) rep[d + 1][i] = find(rep[d][i]);
    cnt[d + 1] = m;
    visit(d + 1, res | ((u64)bit << d), sub);
  }
}
int main(int argc, char **argv) {
  assert(argc >= 2); limit = atoi(argv[1]); assert(limit >= 0 && limit <= 62);
  int root = -1;
  if (argc > 2) { FILE *f = fopen(argv[2], "r"); assert(f); char line[256]; root = newnode();
    while (fgets(line, sizeof line, f)) { unsigned long long r; int b; if (line[0] == '#' || sscanf(line, "%llu %d", &r, &b) != 2) continue;
      int nd = root, i; for (i = 0; i < b && !full[nd]; i++) { int bit = (r >> i) & 1; if (trie[nd][bit] < 0) { int z = newnode(); trie[nd][bit] = z; } nd = trie[nd][bit]; }
      if (i == b) full[nd] = 1; }
    fclose(f); }
  memset(pw, 0, sizeof pw); pw[0][0] = 1;
  for (int i = 1; i < 330; i++) { u128 c = 0; for (int j = 0; j < 4; j++) { c += (u128)pw[i - 1][j] * 3; pw[i][j] = (u64)c; c >>= 64; } if (c) { for (int j = 0; j < 4; j++) pw[i][j] = ~0ull; } }
  assert(scanf("%d %d", &nlab, &nh) == 2);
  for (int i = 0; i <= limit; i++) { lev[i] = malloc((size_t)nlab * sizeof(Lab)); rep[i] = malloc((size_t)nlab * sizeof(int)); }
  par = malloc(nlab * sizeof(int)); hx = malloc(nh * sizeof(int)); hy = malloc(nh * sizeof(int));
  tsize = 16; while (tsize < 4 * nlab) tsize *= 2;
  tab = malloc(tsize * sizeof(int)); tstamp = calloc(tsize, sizeof(int));
  static char buf[400];
  for (int i = 0; i < nlab; i++) { Lab y; memset(&y, 0, sizeof y); assert(scanf("%399s %d", buf, &y.k) == 2); assert(y.k + limit < 160); y.c = i;
    for (char *p = buf; *p; p++) { assert(*p >= '0' && *p <= '9'); u128 c = *p - '0'; for (int j = 0; j < 4; j++) { c += (u128)y.w[j] * 10; y.w[j] = (u64)c; c >>= 64; } assert(c == 0); }
    lev[0][i] = y; rep[0][i] = i; }
  for (int i = 0; i < nh; i++) { int idx; assert(scanf("%d %d %d", &idx, &hx[i], &hy[i]) == 3 && idx == i && hx[i] < nlab && hy[i] < nlab); }
  cnt[0] = nlab;
  if (getenv("LEAVES")) lf = fopen(getenv("LEAVES"), "w");
  if (getenv("MAXNODES")) maxnodes = strtoull(getenv("MAXNODES"), 0, 10);
  visit(0, 0, root);
  printf("limit %d nodes %llu open %llu | M leaves %llu mass %llu | S leaves %llu mass %llu | X leaves %llu mass %llu | (mass unit 2^-%d)\n",
    limit, (unsigned long long)nodes, (unsigned long long)openn, (unsigned long long)leaves[0], (unsigned long long)mass[0],
    (unsigned long long)leaves[1], (unsigned long long)mass[1], (unsigned long long)leaves[2], (unsigned long long)mass[2], limit);
  return 0;
}
