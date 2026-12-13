/* mycheck2 (Pandoro48): mycheck.c plus sound pruning of inert labels: after the merge at each node, a label whose
   component holds no other label and is not the lo/hi arm component is dropped (identical labels stay identical, so such a
   label can only ever join its own component into another one and never connects lo to hi).  Output identical otherwise.
   Own C version of check.py (same method, same input, same output line).  Written from scratch for this part;
   256-bit unsigned labels with overflow asserts.  cc -O2 -o mycheck mycheck.c
   Usage: ./mycheck LIMIT [CLASSES] < labels.txt   (CLASSES: lines "residue bits"; '#' comments)
   With env LEAVES=file the certified leaves are written as "residue depth"; OPEN=file lists the open
   classes at LIMIT; MAXNODES=n aborts after n nodes (the visit order is depth-first, bit 0 first). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <assert.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
typedef struct { u64 w[4]; int k, c; } Lab;
#define MAXD 64
static Lab *lev[MAXD + 1]; static int cnt[MAXD + 1];
static u64 pw[330][4];
static int *ccount, *cstamp, cst;
static int limit, ncomp, *par, tsize, *tab, *tstamp, stamp;
static u64 leaves, mass, openn, nodes, hist[MAXD + 1];
static int (*trie)[2], ntrie, captrie; static char *full;
static FILE *lf, *of; static u64 maxnodes;
static void add(u64 *a, const u64 *b) { u128 c = 0; for (int i = 0; i < 4; i++) { c += (u128)a[i] + b[i]; a[i] = (u64)c; c >>= 64; } assert(c == 0); }
static void step(u64 *a, int *k) {            /* one shortcut step */
  if (a[0] & 1) { u128 c = 1; for (int i = 0; i < 4; i++) { c += (u128)a[i] * 3; a[i] = (u64)c; c >>= 64; } assert(c == 0); (*k)++; }
  for (int i = 0; i < 3; i++) a[i] = (a[i] >> 1) | (a[i + 1] << 63);
  a[3] >>= 1;
}
static int find(int x) { while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; } return x; }
static int newnode(void) { if (ntrie == captrie) { captrie = captrie ? 2 * captrie : 1024; trie = realloc(trie, captrie * sizeof *trie); full = realloc(full, captrie); }
  trie[ntrie][0] = trie[ntrie][1] = -1; full[ntrie] = 0; return ntrie++; }
static void visit(int d, u64 res, int lo, int hi, int node) {
  nodes++;
  if (maxnodes && nodes > maxnodes) { printf("ABORT node budget: leaves %llu open-so-far %llu nodes %llu at residue %llu depth %d\n", (unsigned long long)leaves, (unsigned long long)openn, (unsigned long long)nodes, (unsigned long long)res, d); exit(2); }
  if (lo == hi) { leaves++; mass += 1ull << (limit - d); hist[d]++; if (lf) fprintf(lf, "%llu %d\n", (unsigned long long)res, d); return; }
  if (d == limit) { openn++; if (of) fprintf(of, "%llu %d\n", (unsigned long long)res, d); return; }
  for (int bit = 0; bit < 2; bit++) {
    int sub = node;
    if (node >= 0 && !full[node]) { sub = trie[node][bit]; if (sub < 0) continue; }
    for (int i = 0; i < ncomp; i++) par[i] = i;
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
    { int L = find(lo), H = find(hi); cst++;
      for (int i = 0; i < m; i++) { int c = nx[i].c; if (cstamp[c] != cst) { cstamp[c] = cst; ccount[c] = 0; } ccount[c]++; }
      int j = 0; for (int i = 0; i < m; i++) { int c = nx[i].c; if (ccount[c] > 1 || c == L || c == H) nx[j++] = nx[i]; }
      m = j; }
    cnt[d + 1] = m;
    visit(d + 1, res | ((u64)bit << d), find(lo), find(hi), sub);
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
  int n; assert(scanf("%d %d", &n, &ncomp) == 2);
  for (int i = 0; i <= limit; i++) lev[i] = malloc((size_t)n * sizeof(Lab));
  par = malloc(ncomp * sizeof(int)); ccount = malloc(ncomp * sizeof(int)); cstamp = calloc(ncomp, sizeof(int)); tsize = 16; while (tsize < 4 * n) tsize *= 2;
  tab = malloc(tsize * sizeof(int)); tstamp = calloc(tsize, sizeof(int));
  static char buf[400];
  for (int i = 0; i < n; i++) { Lab y; memset(&y, 0, sizeof y); assert(scanf("%399s %d %d", buf, &y.k, &y.c) == 3); assert(y.k + limit < 160 && y.c >= 0 && y.c < ncomp);
    for (char *p = buf; *p; p++) { assert(*p >= '0' && *p <= '9'); u128 c = *p - '0'; for (int j = 0; j < 4; j++) { c += (u128)y.w[j] * 10; y.w[j] = (u64)c; c >>= 64; } assert(c == 0); }
    lev[0][i] = y; }
  cnt[0] = n;
  if (getenv("LEAVES")) lf = fopen(getenv("LEAVES"), "w");
  if (getenv("OPEN")) of = fopen(getenv("OPEN"), "w");
  if (getenv("MAXNODES")) maxnodes = strtoull(getenv("MAXNODES"), 0, 10);
  visit(0, 0, 0, 1, root);
  printf("leaves %llu mass %llu/%llu open %llu nodes %llu hist", (unsigned long long)leaves, (unsigned long long)mass, 1ull << limit, (unsigned long long)openn, (unsigned long long)nodes);
  for (int i = 0; i <= limit; i++) if (hist[i]) printf(" %d:%llu", i, (unsigned long long)hist[i]);
  printf("\n"); return 0;
}
