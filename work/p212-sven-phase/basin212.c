// Pandoro212: basin densities of positive cycles of T_b over n in [2^e, 2^e + 2^w).
// usage: basin212 b e w
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 U;
#define TABMAX (1 << 18)
static int b; static short cyc[TABMAX]; static int ncyc, cmin[64], per[64];
static U step(U n) { return (n & 1) ? (3 * n + (U)(__int128)b) / 2 : n / 2; }
int main(int argc, char **argv) {
  b = atoi(argv[1]); int e = atoi(argv[2]), w = atoi(argv[3]);
  for (int n0 = 1; n0 < 20000; n0++) {
    U n = n0; for (int i = 0; i < 20000; i++) n = step(n);
    if (cyc[(int)n]) continue;
    U m = n, x = step(n); int l = 1; while (x != n) { if (x < m) m = x; x = step(x); l++; }
    ncyc++; cmin[ncyc] = (int)m; per[ncyc] = l; x = m;
    for (int j = 0; j < l; j++) { cyc[(int)x] = ncyc; x = step(x); }
  }
  long long cnt[64] = {0}, cnt5[64] = {0}, tot = 0, tot5 = 0;
  for (long long t = 1LL << e; t < (1LL << e) + (1LL << w); t++) {
    U n = t; int s = 0;
    while (!(n < TABMAX && cyc[(int)n])) { n = step(n); if (++s > 100000) { printf("stuck %lld\n", t); exit(1); } }
    cnt[cyc[(int)n]]++; tot++;
    if (t % 5 != 0) { cnt5[cyc[(int)n]]++; tot5++; }
  }
  for (int c = 1; c <= ncyc; c++)
    printf("b=%d cycle %d per %d rho %.6f rho_non5 %.6f\n", b, cmin[c], per[c], (double)cnt[c] / tot, (double)cnt5[c] / tot5);
  return 0;
}
