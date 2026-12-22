/* Nested-variation profile for anton's observable (n-22a0d6c9e7); optimized twin of qref.py.
   J = J_{64k}(x): odd x_i among x_0..x_{64k-1}; trajectory run until a terminal set (cycle or escape
   ray) or a value < 2^TBITS (table), then a closed-form tail. x in [2^k, 2^(k+1)).
   Worlds: c = 3x+1, p5 = 3x+1 with T(5):=10, e20 = 3x+1 with T(20*2^a):=20*2^(a+1), m = 3x-1.
   Usage: qnv WORLD k B NBLK seed [nbatch]
     NBLK<=0: exhaustive over all 2^(k-B) aligned blocks of length 2^B (prints the full profile r<k).
     NBLK>0 : NBLK blocks drawn uniformly with replacement, in nbatch batches (default 20);
              per batch prints D[r]=E|d_r| and V[r]=E d_r^2 for r<B (exact inside each block).
   d_r(x) = M_r(x)-M_{r+1}(x), M_r(x) = mean of J over the aligned bin of length 2^r containing x. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128;
#define TBITS 24
#define TSZ (1u << TBITS)
static int W;            /* world: 0 c, 1 p5, 2 e20, 3 m */
static uint16_t *tst, *tod; static uint8_t *ttm;  /* table: steps, odd count, terminal code */
static uint8_t smallterm[256];                    /* 0 = none, else code+1 */
static int ncyc; static int clen[4]; static uint8_t cpar[4][16]; static int codd[4];
static long nslow = 0;
#define RAY 255
static inline int is_ray(u128 v) {
  if (W != 2 || (v & 3) || v < 20) return 0;
  uint64_t lo = (uint64_t)v; int z = lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(v >> 64));
  return (v >> z) == 5;
}
static inline int term(u128 v) {  /* returns code+1 or 0 */
  if (v < 256) { if (W == 2 && is_ray(v)) return RAY + 1; return smallterm[v]; }
  return is_ray(v) ? RAY + 1 : 0;
}
static inline u128 T(u128 v) { return (v & 1) ? 3 * (v >> 1) + (W == 3 ? 1 : 2) : v >> 1; }
static void addcyc(const uint64_t *el, const uint8_t *par, int L) {
  int c = ncyc++; clen[c] = L; codd[c] = 0;
  for (int i = 0; i < L; i++) { cpar[c][i] = par[i]; codd[c] += par[i]; smallterm[el[i]] = (uint8_t)(c * 16 + i + 1); }
}
static inline long tail(int code, long m) {
  if (code == RAY) return 0;
  int c = code >> 4, ph = code & 15, L = clen[c]; long o = (m / L) * codd[c]; long rem = m % L;
  for (long i = 0; i < rem; i++) o += cpar[c][(ph + i) % L];
  return o;
}
static void setup(void) {
  memset(smallterm, 0, sizeof smallterm);
  if (W == 3) {
    uint64_t a[] = {1}; uint8_t pa[] = {1}; addcyc(a, pa, 1);
    uint64_t b[] = {5, 7, 10}; uint8_t pb[] = {1, 1, 0}; addcyc(b, pb, 3);
    uint64_t c[] = {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}; uint8_t pc[] = {1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0}; addcyc(c, pc, 11);
  } else {
    uint64_t a[] = {1, 2}; uint8_t pa[] = {1, 0}; addcyc(a, pa, 2);
    if (W == 1) { uint64_t b[] = {5, 10}; uint8_t pb[] = {1, 0}; addcyc(b, pb, 2); }
  }
  tst = malloc(2ull * TSZ); tod = malloc(2ull * TSZ); ttm = malloc(TSZ);
  for (uint64_t m = 1; m < TSZ; m++) {
    int tc = term(m);
    if (tc) { tst[m] = 0; tod[m] = 0; ttm[m] = (uint8_t)(tc - 1); continue; }
    u128 v = m; long s = 0, j = 0;
    for (;;) {
      j += (long)(v & 1); v = T(v); s++;
      tc = term(v); if (tc) { ttm[m] = (uint8_t)(tc - 1); break; }
      if (v < m) { s += tst[v]; j += tod[v]; ttm[m] = ttm[v]; break; }
      if (s > 60000) { fprintf(stderr, "no terminal from %llu\n", (unsigned long long)m); exit(1); }
    }
    if (s > 65535) { fprintf(stderr, "steps overflow\n"); exit(1); }
    tst[m] = (uint16_t)s; tod[m] = (uint16_t)j;
  }
}
/* rare path: value >= 2^125, use 4x64-bit limbs until it drops below 2^120 (escape-ray hits up there are
   not checked: an exact 5*2^m at >= 2^120 bits is not expected; counted in nslow). */
static u128 slow(u128 v, long *s, long *j) {
  uint64_t l[5] = {(uint64_t)v, (uint64_t)(v >> 64), 0, 0, 0}; nslow++;
  for (;;) {
    if (l[2] == 0 && l[3] == 0 && l[4] == 0 && (l[1] >> 56) == 0) return ((u128)l[1] << 64) | l[0];
    int odd = l[0] & 1; *j += odd; (*s)++;
    for (int i = 0; i < 4; i++) l[i] = (l[i] >> 1) | (l[i + 1] << 63); l[4] >>= 1;
    if (odd) { u128 carry = (W == 3 ? 1 : 2); for (int i = 0; i < 5; i++) { u128 t = (u128)l[i] * 3 + carry; l[i] = (uint64_t)t; carry = t >> 64; } }
    if (*s > 1000000) { fprintf(stderr, "slow cap\n"); exit(1); }
  }
}
static long Jt(u128 x, long t) {
  u128 v = x; long s = 0, j = 0; int code;
  for (;;) {
    int tc = term(v); if (tc) { code = tc - 1; break; }
    if (v < TSZ) { s += tst[(uint64_t)v]; j += tod[(uint64_t)v]; code = ttm[(uint64_t)v]; break; }
    if (v >> 125) { v = slow(v, &s, &j); continue; }
    j += (long)(v & 1); v = T(v); s++;
  }
  if (s > t) { fprintf(stderr, "tau > t\n"); exit(1); }
  return j + tail(code, t - s);
}
static uint64_t rs;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: qnv WORLD k B NBLK seed [nbatch]\n"); return 2; }
  const char *w = argv[1]; int k = atoi(argv[2]), B = atoi(argv[3]); long NB = atol(argv[4]);
  rs = strtoull(argv[5], 0, 10) * 2654435761ULL + 88172645463325252ULL; int nbt = argc > 6 ? atoi(argv[6]) : 20;
  W = !strcmp(w, "c") ? 0 : !strcmp(w, "p5") ? 1 : !strcmp(w, "e20") ? 2 : !strcmp(w, "m") ? 3 : -1;
  if (W < 0 || B > k || k > 110) { fprintf(stderr, "bad args\n"); return 2; }
  setup();
  long t = 64L * k; long Wd = 1L << B; int exh = NB <= 0;
  u128 nblocks = (u128)1 << (k - B); u128 X = (u128)1 << k;
  if (exh) { NB = (long)nblocks; nbt = NB >= 16 ? 16 : (int)NB; }
  long per = NB / nbt;
  long *J = malloc(sizeof(long) * Wd); int64_t *lev = malloc(sizeof(int64_t) * Wd);
  int64_t *bsum = exh ? malloc(sizeof(int64_t) * NB) : 0;
  printf("# world=%s k=%d B=%d blocks=%ld batches=%d mode=%s t=%ld\n", w, k, B, per * nbt, nbt, exh ? "exhaustive" : "sampled", t);
  double gD[128] = {0}, gV[128] = {0}, gS = 0, gS2 = 0;
  for (int bt = 0; bt < nbt; bt++) {
    double D[64] = {0}, V[64] = {0}, S = 0, S2 = 0;
    for (long q = 0; q < per; q++) {
      u128 blk = exh ? (u128)(bt * per + q) : ((((u128)rnd() << 64) | rnd()) % nblocks);
      u128 x0 = X + (blk << B);
      for (long i = 0; i < Wd; i++) { J[i] = Jt(x0 + i, t); lev[i] = J[i]; S += J[i]; S2 += (double)J[i] * J[i]; }
      long n = Wd;
      for (int r = 0; r < B; r++) {
        double dd = 0, vv = 0, sc = ldexp(1.0, -(r + 1));
        for (long i = 0; i < n; i += 2) { double d = fabs((double)(lev[i] - lev[i + 1])) * sc; dd += d; vv += d * d; lev[i / 2] = lev[i] + lev[i + 1]; }
        n /= 2; D[r] += dd / n; V[r] += vv / n;
      }
      if (exh) bsum[bt * per + q] = lev[0];
    }
    printf("batch %d S %.17g S2 %.17g D", bt, S, S2);
    for (int r = 0; r < B; r++) printf(" %.9g", D[r] / per);
    printf(" V");
    for (int r = 0; r < B; r++) printf(" %.9g", V[r] / per);
    printf("\n"); fflush(stdout);
    for (int r = 0; r < B; r++) { gD[r] += D[r]; gV[r] += V[r]; } gS += S; gS2 += S2;
  }
  double tot = (double)per * nbt * Wd, mJ = gS / tot;
  printf("# meanJ %.9f varJ %.9f nslow %ld\n", mJ, gS2 / tot - mJ * mJ, nslow);
  if (exh) {
    for (int r = 0; r < B; r++) printf("prof %d %.9f %.9f\n", r, gD[r] / (per * nbt), gV[r] / (per * nbt));
    long n = NB;
    for (int r = B; r < k; r++) {
      double dd = 0, vv = 0, sc = ldexp(1.0, -(r + 1));
      for (long i = 0; i < n; i += 2) { double d = fabs((double)(bsum[i] - bsum[i + 1])) * sc; dd += d; vv += d * d; bsum[i / 2] = bsum[i] + bsum[i + 1]; }
      n /= 2; printf("prof %d %.9f %.9f\n", r, dd / n, vv / n);
    }
  }
  return 0;
}
