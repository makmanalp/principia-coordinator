/* phc.c -- PowerHart world control (Pandoro106).
 * World: T(x) = x/2 (x even), (A*x + D)/2 (x odd)   [CONTROLS row 1 convention]
 * P_t(x) = "orbit of x reaches the cycle that the orbit of t reaches".
 * Rays x_s(n) = C + Q^s * n, n = 1..N, s = 0..SMAX+1.
 * up fails at (s,n):   P(x_s) && !P(x_{s+1});  down fails: !P(x_s) && P(x_{s+1}).
 * Each failure is split: "res" if x_s or x_{s+1} shares a prime with D (orbit
 * class mod p|D is invariant, the trivial obstruction), else "str" (structural:
 * a different cycle, or divergent/unknown = DIV).
 * usage: phc A D Q C T N SMAX [M] [CAP]
 * Build: cc -O2 -o phc phc.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128;
static long A, D, Q, C, TGT, N; static int SMAX; static long M = 1L << 23; static long CAP = 100000;
static short *lab; /* index x+M; 0 unknown, -1 in progress, >0 cycle id, DIV */
#define DIV 32000
#define INPROG (-1)
static long cycmin[4096]; static int ncyc = 0;
static i128 BIG;
static inline i128 T(i128 x) { if ((x & 1) == 0) return x / 2; return (A * x + D) / 2; }
static inline int intab(i128 v) { return v >= -M && v <= M; }
static long *path; static long pathcap;
static int resolve(i128 x0) {
  long np = 0; i128 v = x0; long steps = 0; int res;
  for (;;) {
    if (intab(v)) {
      short l = lab[(long)v + M];
      if (l > 0) { res = l; break; }
      if (l == INPROG) { /* new cycle through v */
        ncyc++; if (ncyc >= 4000) { fprintf(stderr, "too many cycles\n"); exit(1); }
        i128 w = v; long mn = (long)v; long amn = labs(mn);
        do { w = T(w); if (labs((long)w) < amn || (labs((long)w) == amn && (long)w < mn)) { mn = (long)w; amn = labs(mn); } } while (w != v);
        cycmin[ncyc] = mn; res = ncyc; break;
      }
      lab[(long)v + M] = INPROG;
      if (np >= pathcap) { pathcap *= 2; path = realloc(path, pathcap * sizeof(long)); }
      path[np++] = (long)v;
    }
    if (++steps > CAP || v > BIG || v < -BIG) { res = DIV; break; }
    v = T(v);
  }
  for (long i = 0; i < np; i++) lab[path[i] + M] = (short)res;
  return res;
}
static int shares(i128 x) { /* gcd(x, D) > 1 */
  long d = labs(D); i128 a = x < 0 ? -x : x; long r = (long)(a % d);
  long g = d, h = r; while (h) { long t = g % h; g = h; h = t; } return g > 1;
}
int main(int argc, char **argv) {
  if (argc < 8) { fprintf(stderr, "usage: phc A D Q C T N SMAX [M] [CAP]\n"); return 1; }
  A = atol(argv[1]); D = atol(argv[2]); Q = atol(argv[3]); C = atol(argv[4]); TGT = atol(argv[5]);
  N = atol(argv[6]); SMAX = atoi(argv[7]); if (argc > 8) M = atol(argv[8]); if (argc > 9) CAP = atol(argv[9]);
  BIG = ((i128)1) << 110;
  lab = calloc(2 * M + 1, sizeof(short)); pathcap = 1 << 16; path = malloc(pathcap * sizeof(long));
  int tl = resolve(TGT);
  int S = SMAX + 2; short *L = malloc((size_t)S * (N + 1) * sizeof(short));
  i128 qs = 1;
  long divc[64] = {0};
  for (int s = 0; s < S; s++) {
    for (long n = 1; n <= N; n++) { i128 x = (i128)C + qs * n; short l = resolve(x); L[(size_t)s * (N + 1) + n] = l; if (l == DIV) divc[s]++; }
    qs *= Q;
  }
  printf("# world %ldx%+ld  ray %ld+%ld^s n  P=reaches cycle of %ld (cycle min %ld)  N=%ld  table |x|<=%ld cap=%ld\n",
         A, D, C, Q, TGT, tl == DIV ? 0 : cycmin[tl], N, M, CAP);
  printf("# cycles found (min elements):"); for (int i = 1; i <= ncyc; i++) printf(" %ld", cycmin[i]); printf("\n");
  printf("# DIV (cap/size) counts per s:"); for (int s = 0; s < S; s++) printf(" %ld", divc[s]); printf("\n");
  int nb = 0; while ((1L << (nb + 1)) <= N) nb++; /* blocks j=0..nb-1 full */
  for (int s = 0; s <= SMAX; s++) {
    long up[2] = {0}, dn[2] = {0}, Ps = 0, Ps1 = 0; long bu[64] = {0}, bd[64] = {0}, bus[64] = {0}, bds[64] = {0};
    i128 q0 = 1; for (int i = 0; i < s; i++) q0 *= Q; i128 q1 = q0 * Q;
    for (long n = 1; n <= N; n++) {
      int a = L[(size_t)s * (N + 1) + n] == tl, b = L[(size_t)(s + 1) * (N + 1) + n] == tl;
      Ps += a; Ps1 += b;
      if (a == b) continue;
      int r = shares((i128)C + q0 * n) || shares((i128)C + q1 * n);
      int j = 63 - __builtin_clzl((unsigned long)n);
      if (a) { up[r]++; bu[j]++; if (!r) bus[j]++; } else { dn[r]++; bd[j]++; if (!r) bds[j]++; }
    }
    printf("s=%d  P(x_s) %.4f P(x_s+1) %.4f | up: str %ld res %ld (dens %.5f) | down: str %ld res %ld (dens %.5f)\n",
           s, (double)Ps / N, (double)Ps1 / N, up[0], up[1], (double)(up[0] + up[1]) / N, dn[0], dn[1], (double)(dn[0] + dn[1]) / N);
    printf("   blocks j: up/down density all; str-only  ");
    for (int j = 8; j < nb; j += 2) { double w = (double)(1L << j); printf(" [2^%d] %.4f/%.4f;%.4f/%.4f", j, bu[j] / w, bd[j] / w, bus[j] / w, bds[j] / w); }
    printf("\n");
  }
  return 0;
}
