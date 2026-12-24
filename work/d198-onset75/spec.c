/* Exploration (doubles, not a certificate): growth rate of the exact normaliser of the pair code of
   n-f892b33831 along the Sturmian sequence of block types, versus the Frobenius bound.
   See prep_spec.py for the reduced operator.  t = a/8 (dyadic, so T^t needs only sqrt).
   cc -O3 -o spec spec.c -lm ;  ./spec DIR a nblocks [lexp]
   lexp: L_A = rho_t^lexp; default 1/(2t+1) (the Frobenius-optimal weight). */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define G 243
#define NZ (G * G)
typedef struct { int m; int *off; int nz; int *zs; } Cls;
static Cls *cls[8]; static int ncls[8];
static double L[8][NZ];
static int a8;
static inline double powt(double x) { /* x^(a8/8) */
  double r = 1.0, s1 = sqrt(x), s2 = sqrt(s1), s3 = sqrt(s2);
  int w = a8 >> 3; for (int i = 0; i < w; i++) r *= x;
  if (a8 & 4) r *= s1; if (a8 & 2) r *= s2; if (a8 & 1) r *= s3; return r;
}
static void load(const char *dir, int l, double t, double lexp) {
  char p[512]; snprintf(p, 512, "%s/classes%d.bin", dir, l);
  FILE *f = fopen(p, "rb"); if (!f) { perror(p); exit(1); }
  int n; fread(&n, 4, 1, f); ncls[l] = n; cls[l] = malloc(n * sizeof(Cls));
  for (int i = 0; i < n; i++) { Cls *c = &cls[l][i];
    fread(&c->m, 4, 1, f); c->off = malloc(4 * c->m); fread(c->off, 4, c->m, f);
    fread(&c->nz, 4, 1, f); c->zs = malloc(8 * c->nz); fread(c->zs, 4, 2 * c->nz, f); }
  fclose(f);
  snprintf(p, 512, "%s/sizes%d.bin", dir, l); f = fopen(p, "rb"); if (!f) { perror(p); exit(1); }
  int *sz = malloc(4 * NZ * 19); fread(sz, 4, NZ * 19, f); fclose(f);
  for (int z = 0; z < NZ; z++) { double rho = 0;
    for (int s = 1; s < 19; s++) if (sz[z * 19 + s]) rho += sz[z * 19 + s] * pow((double)s, 1.0 + t);
    L[l][z] = rho > 0 ? pow(rho, lexp) : 0.0; }
  free(sz);
}
static double frob2; /* sum_C mult * m^-t * sum_y T^(2t+1): squared Frobenius norm when L = rho^(1/(2t+1)) */
static void apply(int A, int B, const double *xi, double *out) {
  static double T[NZ], P[NZ]; const double *LA = L[A];
  memset(out, 0, NZ * sizeof(double)); frob2 = 0;
  for (int ci = 0; ci < ncls[B]; ci++) { Cls *c = &cls[B][ci];
    double Xi = 0; long mult = 0;
    for (int i = 0; i < c->nz; i++) { Xi += xi[c->zs[2 * i]] * c->zs[2 * i + 1]; mult += c->zs[2 * i + 1]; }
    memset(T, 0, sizeof T);
    for (int k = 0; k < c->m; k++) { int d3 = c->off[k] / G, d7 = c->off[k] % G; /* T(y) += L(y - d) */
      for (int y3 = 0; y3 < G; y3++) { const double *src = LA + ((y3 - d3 + G) % G) * G; double *dst = T + y3 * G;
        for (int y7 = 0; y7 < d7; y7++) dst[y7] += src[y7 - d7 + G];
        for (int y7 = d7; y7 < G; y7++) dst[y7] += src[y7 - d7]; } }
    double f2 = 0;
    for (int y = 0; y < NZ; y++) { double pw = powt(T[y]); f2 += pw * pw * T[y]; P[y] = pw * Xi; }
    frob2 += mult * f2 / powt((double)c->m);
    if (Xi == 0) continue;
    for (int k = 0; k < c->m; k++) { int d3 = c->off[k] / G, d7 = c->off[k] % G; /* out(z) += P(z + d) */
      for (int z3 = 0; z3 < G; z3++) { const double *src = P + ((z3 + d3) % G) * G; double *dst = out + z3 * G;
        for (int z7 = 0; z7 < G - d7; z7++) dst[z7] += src[z7 + d7];
        for (int z7 = G - d7; z7 < G; z7++) dst[z7] += src[z7 + d7 - G]; } }
  }
  for (int z = 0; z < NZ; z++) out[z] = LA[z] > 0 ? out[z] / powt(LA[z]) : 0.0;
}
int main(int argc, char **argv) {
  const char *dir = argv[1]; a8 = atoi(argv[2]); int nb = atoi(argv[3]);
  double t = a8 / 8.0, lexp = argc > 4 ? atof(argv[4]) : 1.0 / (2 * t + 1);
  load(dir, 5, t, lexp); load(dir, 7, t, lexp);
  double a = log(3) / log(2), phi = (8 - 5 * a) / (2 * a - 3), th = 0.3;
  double *xi = malloc(NZ * sizeof(double)), *yo = malloc(NZ * sizeof(double));
  int prev = (th >= 1 - phi) ? 7 : 5;
  for (int z = 0; z < NZ; z++) xi[z] = L[prev][z] > 0 ? 1.0 : 0.0;
  double tot = 0, tot2 = 0, ftot = 0; int n2 = 0;
  for (int s = 1; s <= nb; s++) {
    th += phi; th -= floor(th); int cur = (th >= 1 - phi) ? 7 : 5;      /* cur = older block */
    apply(cur, prev, xi, yo);
    double nrm = 0; for (int z = 0; z < NZ; z++) nrm += yo[z];
    for (int z = 0; z < NZ; z++) xi[z] = yo[z] / nrm;
    double lg = log(nrm) / log(3), fl = 0.5 * log(frob2) / log(3); tot += lg; ftot += fl;
    if (s > nb / 2) { tot2 += lg; n2++; }
    printf("s=%d pair %d%d growth %.6f frob %.6f | mean %.6f mean2 %.6f frobmean %.6f\n", s, cur, prev, lg, fl, tot / s, n2 ? tot2 / n2 : 0.0, ftot / s);
    fflush(stdout); prev = cur;
  }
  double dpb = 5 + 2 * phi, alpha = 1 / t;
  printf("t=%g alpha=%.5f rate/pair=%.6f coefficient=%.6f (frobenius along the same pairs: %.6f, coefficient %.6f)\n",
         t, alpha, tot2 / n2, alpha * (tot2 / n2) / dpb, ftot / nb, alpha * (ftot / nb) / dpb);
  return 0;
}
