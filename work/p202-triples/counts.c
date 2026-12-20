/* Pandoro202: fast singles/pairs/triples counts for column labels f(2^k n + r), n = 1..X.
   World d: T(m) = m/2 (m even), (3m+d)/2 (m odd), positive integers, d in {-1, 1, 5}.
   Usage: counts d logXmax kmin kmax nsample seed X1 [X2 ...]   (each Xj <= 2^logXmax, multiple of 64)
   Output (stdout): "L name k" headers, then S r c.., P i j c.., T i j l c.. (one count per checkpoint Xj).
   Triples: all if C(2^k,3) <= nsample, else nsample random distinct triples (xorshift64, seed).
   Labels: basin indicators (by cycle minimum), [5|m] for d = 5, avoid-5 and reach-1 for d = 1.
   Same definitions as triples_ref.py (the stdlib reference). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
static int D;
static uint8_t *lab; /* low 5 bits: basin index; bit 5: visits 5 */
static uint64_t cmins[32];
static int ncm = 0;
static int basin_index(uint64_t c) {
  for (int i = 0; i < ncm; i++) if (cmins[i] == c) return i;
  if (ncm >= 31) { fprintf(stderr, "too many cycles\n"); exit(2); }
  cmins[ncm] = c; return ncm++;
}
static u128 step(u128 m) {
  if (!(m & 1)) return m / 2;
  return D >= 0 ? (3 * m + (u128)D) / 2 : (3 * m - (u128)(-D)) / 2;
}
/* small m: brute force cycle detection (m < 4096) */
static void small_label(uint64_t m) {
  uint64_t seen[20000]; int len = 0; u128 x = m; int v5 = 0;
  for (;;) {
    for (int i = 0; i < len; i++) if (seen[i] == (uint64_t)x) {
      uint64_t mn = seen[i]; for (int j = i; j < len; j++) if (seen[j] < mn) mn = seen[j];
      lab[m] = (uint8_t)(basin_index(mn) | (v5 ? 32 : 0)); return; }
    if (x == 5) v5 = 1;
    if (len >= 20000) { fprintf(stderr, "no cycle from %llu\n", (unsigned long long)m); exit(3); }
    seen[len++] = (uint64_t)x; x = step(x);
  }
}
static uint64_t rng;
static uint64_t xs(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
int main(int argc, char **argv) {
  if (argc < 8) { fprintf(stderr, "usage\n"); return 1; }
  D = atoi(argv[1]); int logX = atoi(argv[2]), kmin = atoi(argv[3]), kmax = atoi(argv[4]);
  long nsample = atol(argv[5]); rng = strtoull(argv[6], 0, 10) | 1;
  int ncp = argc - 7; long cps[16]; for (int i = 0; i < ncp; i++) cps[i] = atol(argv[7 + i]);
  long X = 1L << logX; uint64_t M = ((uint64_t)X + 1) << kmax;
  lab = malloc(M); if (!lab) return 4;
  basin_index(1);
  for (uint64_t m = 1; m < M; m++) {
    if (m < 4096) { small_label(m); continue; }
    u128 x = m; long s = 0;
    while (x >= m) { x = step(x); if (++s > 100000) { fprintf(stderr, "cap at %llu\n", (unsigned long long)m); return 5; } }
    lab[m] = lab[(uint64_t)x]; /* m > 5: path m..x-1 is >= m, so visits-5 and basin pass down */
  }
  fprintf(stderr, "world %d: %d cycles:", D, ncm);
  for (int i = 0; i < ncm; i++) fprintf(stderr, " %llu", (unsigned long long)cmins[i]);
  fprintf(stderr, "\n");
  /* label list */
  int nl = 0; char names[40][16]; int kind[40], arg[40];
  for (int i = 0; i < ncm; i++) { if (D == 1) break; snprintf(names[nl], 16, "B%llu", (unsigned long long)cmins[i]); kind[nl] = 0; arg[nl] = i; nl++; }
  if (D == 5) { snprintf(names[nl], 16, "div5"); kind[nl] = 1; arg[nl] = 0; nl++; }
  if (D == 1) { snprintf(names[nl], 16, "avoid5"); kind[nl] = 2; nl++; snprintf(names[nl], 16, "reach1"); kind[nl] = 0; arg[nl] = 0; nl++; }
  long W = X / 64;
  for (int L = 0; L < nl; L++) for (int k = kmin; k <= kmax; k++) {
    int C = 1 << k; uint64_t *col = calloc((size_t)C * W, 8);
    for (int r = 0; r < C; r++) for (long n = 1; n <= X; n++) {
      uint64_t m = ((uint64_t)n << k) + r; int b;
      if (kind[L] == 0) b = (lab[m] & 31) == arg[L];
      else if (kind[L] == 1) b = (m % 5) == 0;
      else b = !(lab[m] & 32);
      if (b) col[(size_t)r * W + (n - 1) / 64] |= 1ULL << ((n - 1) % 64);
    }
    printf("L %s %d\n", names[L], k);
    long cnt[16];
#define EMIT(EXPR) do { long acc = 0; int cp = 0; for (long w = 0; w < W && cp < ncp; w++) { acc += __builtin_popcountll(EXPR); \
      while (cp < ncp && (w + 1) * 64 == cps[cp]) cnt[cp++] = acc; } for (int c = 0; c < ncp; c++) printf(" %ld", cnt[c]); printf("\n"); } while (0)
    for (int r = 0; r < C; r++) { uint64_t *a = col + (size_t)r * W; printf("S %d", r); EMIT(a[w]); }
    for (int i = 0; i < C; i++) for (int j = i + 1; j < C; j++) {
      uint64_t *a = col + (size_t)i * W, *b = col + (size_t)j * W; printf("P %d %d", i, j); EMIT(a[w] & b[w]); }
    long tot = (long)C * (C - 1) * (C - 2) / 6;
    if (tot <= nsample) {
      for (int i = 0; i < C; i++) for (int j = i + 1; j < C; j++) for (int l = j + 1; l < C; l++) {
        uint64_t *a = col + (size_t)i * W, *b = col + (size_t)j * W, *c = col + (size_t)l * W;
        printf("T %d %d %d", i, j, l); EMIT(a[w] & b[w] & c[w]); }
    } else {
      uint8_t *used = calloc((size_t)C * C * C, 1); long got = 0;
      while (got < nsample) {
        int i = xs() % C, j = xs() % C, l = xs() % C;
        if (i == j || j == l || i == l) continue;
        int t; if (i > j) { t = i; i = j; j = t; } if (j > l) { t = j; j = l; l = t; } if (i > j) { t = i; i = j; j = t; }
        size_t key = ((size_t)i * C + j) * C + l; if (used[key]) continue; used[key] = 1; got++;
        uint64_t *a = col + (size_t)i * W, *b = col + (size_t)j * W, *c = col + (size_t)l * W;
        printf("T %d %d %d", i, j, l); EMIT(a[w] & b[w] & c[w]); }
      free(used);
    }
    free(col); fflush(stdout);
  }
  return 0;
}
