/* forest2.c (Dingus34: forest.c of Dingus33 with one change, the hash table is one array of (stamp, index) slots filled in
   blocks of 32 with prefetch; same insertion order, hence the same output; checked equal to forest.c on prefixes).
   forest.c (Dingus33, own code; grown from our work/neighbour-rays/mycheck.c, written from the method only).
   Multi-helper 2-adic forest on a buyer family B(t) = A + S t.

   Input (stdin): "NV NC", then NV lines "a k c": the affine vertex a + 3^k t in helper-component c
   (components 0 and 1 are those of the two arms T(B), T(9B-1); label 0 is T(B); FIRST label of component 1 is T(9B-1)).
   A node is a class t = res mod 2^d.  Going down one binary digit applies one shortcut step to every vertex
   (x -> x/2 or (3x+1)/2 on the form in the new parameter); equal forms are identified and their components joined.
   A node is a LEAF when the two arm components are joined.  192-bit unsigned constants, overflow asserted.

   cc -O2 -o forest forest.c
   ./forest LIMIT < labels.txt        full depth-first search to depth LIMIT (bit 0 first)
   env CLASSES=file   lines "residue bits": search only inside these cylinders (the sieve); '#' comments
       LEAVES=file    write "residue depth" per leaf
       WIT=file       write per leaf "L residue depth" and the hop chain "C u v": labels u, v have EQUAL forms on the leaf
                      class, comp(u) = component reached so far (first hop: 0), comp(v) = next; the last v is in component 1
       OPEN=file      write the open classes at LIMIT
       MAXNODES=n     stop after n nodes (output is then marked PARTIAL)
       PATHS=file     single-branch mode: one residue (decimal, < 2^64) per line; prints "residue depth" or "residue OPEN"
   Output: R_d (open nodes per depth) and leaves per depth. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <assert.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
#define NW 3
#define KMAX 120
typedef struct { u64 w[NW]; int c; int k; } Lab;
#define MAXD 63
static Lab *lev[MAXD + 2]; static int cnt[MAXD + 2]; static int *map[MAXD + 2];
static u64 pw[KMAX + 1][NW];
static int limit, nv, ncomp, *par, tsize, stamp, *newidx;
static u64 leaves, openn, nodes, hist[MAXD + 2], rd[MAXD + 2];
static int (*trie)[2], ntrie, captrie; static char *full;
static FILE *lf, *of, *wf; static u64 maxnodes; static int partial;
/* witness scratch */
static int *comp0, *cstart, *clab, *mstart, *mlab, *cseen, *dist, *pu, *pv, *pp, *queue;

static void add(u64 *a, const u64 *b) { u128 c = 0; for (int i = 0; i < NW; i++) { c += (u128)a[i] + b[i]; a[i] = (u64)c; c >>= 64; } assert(c == 0); }
static void step(u64 *a, int *k) {
  if (a[0] & 1) { u128 c = 1; for (int i = 0; i < NW; i++) { c += (u128)a[i] * 3; a[i] = (u64)c; c >>= 64; } assert(c == 0); (*k)++; }
  for (int i = 0; i < NW - 1; i++) a[i] = (a[i] >> 1) | (a[i + 1] << 63);
  a[NW - 1] >>= 1;
}
static int find(int x) { while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; } return x; }
static int newnode(void) { if (ntrie == captrie) { captrie = captrie ? 2 * captrie : 1024; trie = realloc(trie, captrie * sizeof *trie); full = realloc(full, captrie); }
  trie[ntrie][0] = trie[ntrie][1] = -1; full[ntrie] = 0; return ntrie++; }

/* level d -> level d+1 along digit `bit`; joins components of colliding forms; relabels with representatives */
typedef struct { int stamp; int idx; } Slot;
static Slot *slot;
#define BLK 32
static void advance(int d, int bit) {
  if (!lev[d + 1]) { lev[d + 1] = malloc((size_t)nv * sizeof(Lab)); assert(lev[d + 1]); if (wf) { map[d + 1] = malloc((size_t)nv * sizeof(int)); assert(map[d + 1]); } }
  for (int i = 0; i < ncomp; i++) par[i] = i;
  stamp++; int m = 0; Lab *nx = lev[d + 1]; Lab *old = lev[d]; int n = cnt[d];
  Lab blk[BLK]; unsigned hs[BLK];
  for (int i0 = 0; i0 < n; i0 += BLK) {
    int nb = n - i0 < BLK ? n - i0 : BLK;
    for (int j = 0; j < nb; j++) {
      Lab y = old[i0 + j];
      if (bit) add(y.w, pw[y.k]);
      step(y.w, &y.k); assert(y.k < KMAX);
      u64 h = y.w[0] * 0x9E3779B97F4A7C15ull ^ y.w[1] * 0xC2B2AE3D27D4EB4Full ^ y.w[2] * 0x165667B19E3779F9ull ^ ((u64)y.k << 40);
      h ^= h >> 29; hs[j] = (unsigned)h & (tsize - 1); blk[j] = y;
      __builtin_prefetch(&slot[hs[j]], 1);
    }
    for (int j = 0; j < nb; j++) {
      Lab y = blk[j]; int i = i0 + j;
      for (unsigned s = hs[j];; s = (s + 1) & (tsize - 1)) {
        if (slot[s].stamp != stamp) { slot[s].stamp = stamp; slot[s].idx = m; newidx[i] = m; nx[m++] = y; break; }
        Lab *o = &nx[slot[s].idx];
        if (o->k == y.k && o->w[0] == y.w[0] && o->w[1] == y.w[1] && o->w[2] == y.w[2]) { int a = find(o->c), b = find(y.c); if (a != b) par[a] = b; newidx[i] = slot[s].idx; break; }
      }
    }
  }
  for (int i = 0; i < m; i++) nx[i].c = find(nx[i].c);
  cnt[d + 1] = m;
  if (wf) { int *md = map[d], *me = map[d + 1]; for (int i = 0; i < nv; i++) me[i] = newidx[md[i]]; }
}
static void witness(int d, u64 res) {
  int n = cnt[d]; int *md = map[d];
  fprintf(wf, "L %llu %d\n", (unsigned long long)res, d);
  memset(mstart, 0, sizeof(int) * (n + 2));
  for (int i = 0; i < nv; i++) mstart[md[i] + 2]++;
  for (int i = 0; i < n; i++) mstart[i + 2] += mstart[i + 1];
  for (int i = 0; i < nv; i++) mlab[mstart[md[i] + 1]++] = i;      /* cell x holds mlab[mstart[x] .. mstart[x+1]) */
  memset(cseen, 0, sizeof(int) * n);
  for (int i = 0; i < ncomp; i++) dist[i] = -1;
  int qh = 0, qt = 0; dist[0] = 0; queue[qt++] = 0;
  while (qh < qt && dist[1] < 0) { int a = queue[qh++];
    for (int j = cstart[a]; j < cstart[a + 1]; j++) { int u = clab[j], x = md[u]; if (cseen[x]) continue; cseen[x] = 1;
      for (int e = mstart[x]; e < mstart[x + 1]; e++) { int v = mlab[e], b = comp0[v];
        if (dist[b] < 0) { dist[b] = dist[a] + 1; pp[b] = a; pu[b] = u; pv[b] = v; queue[qt++] = b; } } } }
  assert(dist[1] >= 0);
  int m = dist[1], b = 1; int *chain = queue;                       /* reuse */
  for (int h = m - 1; h >= 0; h--) { chain[2 * h] = pu[b]; chain[2 * h + 1] = pv[b]; b = pp[b]; }
  assert(b == 0);
  for (int h = 0; h < m; h++) fprintf(wf, "C %d %d\n", chain[2 * h], chain[2 * h + 1]);
}
static void visit(int d, u64 res, int lo, int hi, int node) {
  if (partial) return;
  nodes++;
  if (maxnodes && nodes > maxnodes) { partial = 1; return; }
  if (lo == hi) { leaves++; hist[d]++; if (lf) fprintf(lf, "%llu %d\n", (unsigned long long)res, d); if (wf) witness(d, res); return; }
  rd[d]++;
  if (d == limit) { openn++; if (of) fprintf(of, "%llu %d\n", (unsigned long long)res, d); return; }
  for (int bit = 0; bit < 2; bit++) {
    int sub = node;
    if (node >= 0 && !full[node]) { sub = trie[node][bit]; if (sub < 0) continue; }
    advance(d, bit);
    visit(d + 1, res | ((u64)bit << d), find(lo), find(hi), sub);
  }
}
int main(int argc, char **argv) {
  assert(argc >= 2); limit = atoi(argv[1]); assert(limit >= 0 && limit <= MAXD);
  int root = -1;
  if (getenv("CLASSES")) { FILE *f = fopen(getenv("CLASSES"), "r"); assert(f); char line[256]; root = newnode();
    while (fgets(line, sizeof line, f)) { unsigned long long r; int b; if (line[0] == '#' || sscanf(line, "%llu %d", &r, &b) != 2) continue;
      int nd = root, i; for (i = 0; i < b && !full[nd]; i++) { int bit = (r >> i) & 1; if (trie[nd][bit] < 0) { int z = newnode(); trie[nd][bit] = z; } nd = trie[nd][bit]; }
      if (i == b) full[nd] = 1; }
    fclose(f); }
  memset(pw, 0, sizeof pw); pw[0][0] = 1;
  for (int i = 1; i <= KMAX; i++) { u128 c = 0; for (int j = 0; j < NW; j++) { c += (u128)pw[i - 1][j] * 3; pw[i][j] = (u64)c; c >>= 64; } assert(c == 0); }
  assert(scanf("%d %d", &nv, &ncomp) == 2); assert(ncomp >= 2);
  if (getenv("WIT")) wf = fopen(getenv("WIT"), "w");
  lev[0] = malloc((size_t)nv * sizeof(Lab)); newidx = malloc((size_t)nv * sizeof(int));
  par = malloc(ncomp * sizeof(int)); tsize = 16; while (tsize < 4 * nv) tsize *= 2;
  slot = calloc(tsize, sizeof(Slot));
  static char buf[400];
  for (int i = 0; i < nv; i++) { Lab y; memset(&y, 0, sizeof y); assert(scanf("%399s %d %d", buf, &y.k, &y.c) == 3); assert(y.k + limit < KMAX && y.c >= 0 && y.c < ncomp);
    for (char *p = buf; *p; p++) { assert(*p >= '0' && *p <= '9'); u128 c = *p - '0'; for (int j = 0; j < NW; j++) { c += (u128)y.w[j] * 10; y.w[j] = (u64)c; c >>= 64; } assert(c == 0); }
    lev[0][i] = y; }
  assert(lev[0][0].c == 0);
  cnt[0] = nv;
  if (wf) { map[0] = malloc((size_t)nv * sizeof(int)); for (int i = 0; i < nv; i++) map[0][i] = i;
    comp0 = malloc((size_t)nv * sizeof(int)); cstart = calloc(ncomp + 2, sizeof(int)); clab = malloc((size_t)nv * sizeof(int));
    for (int i = 0; i < nv; i++) { comp0[i] = lev[0][i].c; cstart[comp0[i] + 2]++; }
    for (int i = 0; i < ncomp; i++) cstart[i + 2] += cstart[i + 1];
    for (int i = 0; i < nv; i++) clab[cstart[comp0[i] + 1]++] = i;
    mstart = malloc((size_t)(nv + 2) * sizeof(int)); mlab = malloc((size_t)nv * sizeof(int)); cseen = malloc((size_t)nv * sizeof(int));
    dist = malloc(ncomp * sizeof(int)); pu = malloc(ncomp * sizeof(int)); pv = malloc(ncomp * sizeof(int)); pp = malloc(ncomp * sizeof(int));
    queue = malloc((size_t)(2 * ncomp + 2) * sizeof(int)); }
  if (getenv("LEAVES")) lf = fopen(getenv("LEAVES"), "w");
  if (getenv("OPEN")) of = fopen(getenv("OPEN"), "w");
  if (getenv("MAXNODES")) maxnodes = strtoull(getenv("MAXNODES"), 0, 10);
  if (getenv("PATHS")) { FILE *f = fopen(getenv("PATHS"), "r"); assert(f); unsigned long long r;
    while (fscanf(f, "%llu", &r) == 1) { int lo = 0, hi = 1, d = 0;
      while (lo != hi && d < limit) { advance(d, (int)((r >> d) & 1)); lo = find(lo); hi = find(hi); d++; }
      if (lo == hi) printf("%llu %d\n", r, d); else printf("%llu OPEN\n", r);
      fflush(stdout); }
    return 0; }
  visit(0, 0, 0, 1, root);
  printf("%s leaves %llu open-at-limit %llu nodes %llu limit %d\n", partial ? "PARTIAL" : "DONE", (unsigned long long)leaves, (unsigned long long)openn, (unsigned long long)nodes, limit);
  printf("R_d:"); for (int i = 0; i <= limit; i++) printf(" %d:%llu", i, (unsigned long long)rd[i]); printf("\n");
  printf("leaves_at_d:"); for (int i = 0; i <= limit; i++) if (hist[i]) printf(" %d:%llu", i, (unsigned long long)hist[i]); printf("\n");
  if (lf) fclose(lf); if (of) fclose(of); if (wf) fclose(wf);
  return 0;
}
