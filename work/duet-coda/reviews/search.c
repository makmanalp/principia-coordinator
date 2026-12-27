/* Coda: independent replay of alfredrossi n-8480a4ceaf §§4-5 (own code).
   Forward residues mod P=2^31 by brute force over all y; backward residues mod Q=3^18 by DFS from every y;
   per-row CRT join on [T, T+W); continuation of each offset through date 90 in band [lo, hi]. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
static const int B[37] = {-29,-27,-26,-24,-23,-21,-19,-18,-16,-15,-13,-11,-10,-8,-7,-5,-4,-2,0,1,3,4,6,8,9,11,12,14,15,17,19,20,22,23,25,27,28};
#define BI(i) B[(i)+18]
static int Pexp(int i) { return BI(i+1) - BI(i); }  /* P_i = 2^{B_{i+1}-B_i} */
static const uint64_t P = 1ull << 31;
static uint64_t Q;
static int cmpu(const void *a, const void *b) { uint64_t x = *(const uint64_t*)a, y = *(const uint64_t*)b; return x < y ? -1 : x > y; }
static int fidx(uint64_t F) { return F == 1 ? 0 : F == 2 ? 1 : 2; }
/* backward DFS: does a path of 18 steps exist from z (class mod 3^{18-j}) with required factor e at depth j? */
static int back(int64_t z, int e, int j) {
  if (j == 18) return 1;
  int pe = Pexp(-j-1); int64_t p = 1ll << pe;
  static const int ev[3] = {1, 2, 4};
  for (int k = 0; k < 3; k++) {
    int e2 = ev[k];
    if (2 * e2 > p * e) continue;
    int64_t x = p * z - e2;
    if (((x % 3) + 3) % 3) continue;
    if (back(x / 3 - ((x < 0 && x % 3) ? 1 : 0), e2, j + 1)) return 1;
  }
  return 0;
}
static void u128str(u128 v, char *s) { char t[64]; int n = 0; if (!v) { strcpy(s, "0"); return; } while (v) { t[n++] = '0' + (int)(v % 10); v /= 10; } for (int i = 0; i < n; i++) s[i] = t[n-1-i]; s[n] = 0; }
int main(void) {
  Q = 1; for (int i = 0; i < 18; i++) Q *= 3;
  /* forward */
  uint64_t *Af[3]; size_t nA[3] = {0,0,0}, capA = 4000000;
  for (int f = 0; f < 3; f++) Af[f] = malloc(capA * sizeof(uint64_t));
  for (uint64_t y = 1; y < P; y++) {
    uint64_t z = y, F0 = y & (~y + 1);
    if (F0 > 4) continue;
    int ok = 1;
    for (int i = 0; i < 18; i++) {
      uint64_t F = z & (~z + 1);
      if (F > 4) { ok = 0; break; }
      uint64_t num = 3 * z + F; int pe = Pexp(i);
      if (num & ((1ull << pe) - 1)) { ok = 0; break; }
      z = num >> pe;
    }
    if (!ok || (z & 7) == 0) continue;
    int fi = fidx(F0); Af[fi][nA[fi]++] = y;
  }
  printf("forward residues f=1,2,4: %zu %zu %zu\n", nA[0], nA[1], nA[2]); fflush(stdout);
  /* backward */
  uint64_t *Df[3]; size_t nD[3] = {0,0,0};
  for (int f = 0; f < 3; f++) Df[f] = malloc(1400000 * sizeof(uint64_t));
  static const int fv[3] = {1, 2, 4};
  for (uint64_t y = 0; y < Q; y++)
    for (int f = 0; f < 3; f++)
      if (back((int64_t)y, fv[f], 0)) Df[f][nD[f]++] = y;
  printf("distinct backward residues f=1,2,4: %zu %zu %zu\n", nD[0], nD[1], nD[2]); fflush(stdout);
  /* E_f = Qinv * a mod P, sorted */
  uint64_t Qinv = 1; for (int i = 0; i < 6; i++) Qinv = (Qinv * (2 - Q * Qinv)) & (P - 1);
  uint64_t *Ef[3];
  for (int f = 0; f < 3; f++) { Ef[f] = malloc(nA[f] * sizeof(uint64_t)); for (size_t i = 0; i < nA[f]; i++) Ef[f][i] = (Qinv * Af[f][i]) & (P - 1); qsort(Ef[f], nA[f], sizeof(uint64_t), cmpu); }
  /* rows */
  uint64_t Arow[56]; Arow[0] = 9088; for (int j = 0; j < 55; j++) Arow[j+1] = 519 * Arow[j] / 500;
  uint64_t total = 0, tot35 = 0, tot90 = 0;
  for (int j = 0; j < 56; j++) {
    u128 T = (u128)Arow[j] << 60; uint64_t N = j < 19 ? (1ull << 36) : (1ull << 37), W = 4 * N;
    u128 lo = (T * 1000) / 4438, hi = (T * 8000) / 4272;
    uint64_t Tq = (uint64_t)(T % Q);
    uint64_t cnt = 0, n35 = 0, n90 = 0; int lastmax = -1; uint64_t argt = 0;
    for (int f = 0; f < 3; f++) {
      for (size_t ri = 0; ri < nD[f]; ri++) {
        uint64_t d = (Df[f][ri] + Q - Tq) % Q;
        uint64_t b = (uint64_t)(((u128)Qinv * (d & (P - 1))) & (P - 1));
        uint64_t L = (W - d + Q - 1) / Q;  /* k in [0, L) */
        /* find u in [b, b+L) circular */
        for (int pass = 0; pass < 2; pass++) {
          uint64_t s, e;
          if (pass == 0) { s = b; e = b + L < P ? b + L : P; }
          else { if (b + L <= P) break; s = 0; e = b + L - P; }
          size_t lo_i = 0, hi_i = nA[f];
          while (lo_i < hi_i) { size_t m = (lo_i + hi_i) / 2; if (Ef[f][m] < s) lo_i = m + 1; else hi_i = m; }
          for (size_t q = lo_i; q < nA[f] && Ef[f][q] < e; q++) {
            uint64_t k = (Ef[f][q] - b) & (P - 1);
            uint64_t t = d + k * Q;
            if (t >= W) { fprintf(stderr, "t>=W?\n"); exit(1); }
            cnt++;
            u128 x = (T + t) / fv[f];
            if ((T + t) % fv[f]) { fprintf(stderr, "nondivisible\n"); exit(1); }
            int fail = 91;
            for (int dt = 0; dt <= 90; dt++) {
              if (x < lo || x > hi) { fail = dt; break; }
              u128 y = 3 * x + 1; while (!(y & 1)) y >>= 1; x = y;
            }
            if (fail > 35) n35++;
            if (fail == 91) n90++;
            if (fail - 1 > lastmax) { lastmax = fail - 1; argt = t; }
          }
        }
      }
    }
    total += cnt; tot35 += n35; tot90 += n90;
    printf("A=%llu offsets=%llu at35=%llu at90=%llu lastdate=%d (t=%llu)\n", (unsigned long long)Arow[j], (unsigned long long)cnt, (unsigned long long)n35, (unsigned long long)n90, lastmax, (unsigned long long)argt);
    fflush(stdout);
  }
  printf("TOTAL offsets=%llu at35=%llu at90=%llu\n", (unsigned long long)total, (unsigned long long)tot35, (unsigned long long)tot90);
  char s1[64]; u128str(((u128)43478 << 60) + 137143451745ull, s1); printf("check: T+t for A=43478, t=137143451745 = %s\n", s1);
  return 0;
}
