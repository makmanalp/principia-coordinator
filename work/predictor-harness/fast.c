/* Fast label tables and merge depths for the predictor harness; mirrors core.py exactly.
   phfast labels D N OUT       -> OUT (N bytes) and OUT.cycles (one cycle minimum per line)
   phfast merge D K R S J OUT  -> OUT (2^J bytes of merge depth, 255 = none by K+J) */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128;
#define UNRES 0xFF
static long long D;
static int stepc(i128 *y) { /* returns 0 on overflow / non-positive */
  i128 v = *y;
  v = (v & 1) ? (3 * v + D) / 2 : v / 2;
  if (v >= ((i128)1 << 64) || v < 0) return 0;
  *y = v; return 1;
}
static i128 cyc[64]; static int ncyc = 0;
static int reg(i128 m) {
  for (int i = 0; i < ncyc; i++) if (cyc[i] == m) return i;
  if (ncyc == 64) return 63;
  cyc[ncyc] = m; return ncyc++;
}
static int cycle_min(i128 y, i128 *out) {
  long long power = 1, lam = 1; i128 tort = y, hare = y;
  if (!stepc(&hare)) return 0;
  while (tort != hare) {
    if (power == lam) { tort = hare; power *= 2; lam = 0; }
    if (!stepc(&hare)) return 0;
    lam++;
    if (power > 1000000) return 0;
  }
  i128 m = hare, z = hare; if (!stepc(&z)) return 0;
  while (z != hare) { if (z < m) m = z; if (!stepc(&z)) return 0; }
  *out = m; return 1;
}
int main(int argc, char **argv) {
  if (argc >= 5 && !strcmp(argv[1], "labels")) {
    D = atoll(argv[2]); long long N = atoll(argv[3]);
    unsigned char *lab = malloc(N); memset(lab, UNRES, N);
    for (long long x = 1; x < N; x++) {
      i128 y = x; int v5 = (x == 5), out = UNRES; long long steps = 0;
      for (;;) {
        if (!stepc(&y)) break;
        steps++; if (y == 5) v5 = 1;
        if (y < x) { int ly = lab[(long long)y];
          out = ly == UNRES ? UNRES : ((ly & 63) | ((v5 || (ly & 64)) ? 64 : 0)); break; }
        if (y == x) { out = reg(x) | (v5 ? 64 : 0); break; }
        if (steps > 10000) { i128 m; if (cycle_min(y, &m)) out = reg(m) | (v5 ? 64 : 0); break; }
      }
      lab[x] = (out == UNRES || (out & 63) < 63) ? out : UNRES;
    }
    FILE *f = fopen(argv[4], "wb"); fwrite(lab, 1, N, f); fclose(f);
    char cp[4096]; snprintf(cp, sizeof cp, "%s.cycles", argv[4]);
    f = fopen(cp, "w"); for (int i = 0; i < ncyc; i++) fprintf(f, "%llu\n", (unsigned long long)cyc[i]); fclose(f);
    return 0;
  }
  if (argc >= 8 && !strcmp(argv[1], "merge")) {
    D = atoll(argv[2]); int K = atoi(argv[3]); long long R = atoll(argv[4]), S = atoll(argv[5]);
    int J = atoi(argv[6]); long long M = 1LL << J;
    unsigned char *md = malloc(M);
    for (long long n = 0; n < M; n++) {
      i128 p = (n << K) + R, q = (n << K) + S; int tp = 0, tq = 0, out = 255;
      for (int i = 1; i <= K + J; i++) {
        tp += (int)(p & 1); tq += (int)(q & 1);
        if (!stepc(&p) || !stepc(&q)) break;
        if (i >= K && p == q && tp == tq) { out = i; break; }
      }
      md[n] = (unsigned char)out;
    }
    FILE *f = fopen(argv[7], "wb"); fwrite(md, 1, M, f); fclose(f);
    return 0;
  }
  fprintf(stderr, "usage: phfast labels D N OUT | merge D K R S J OUT\n"); return 2;
}
