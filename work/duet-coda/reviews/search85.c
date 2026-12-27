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

static int Dmin[151], Dmax[151];
typedef struct { uint64_t t, z; uint8_t D; } surv_t;
int main(void) {
  Q = 1; for (int i = 0; i < 18; i++) Q *= 3;
  FILE *fb = fopen("dbounds.txt", "r"); for (int i = 0; i < 151; i++) { int ii; if (fscanf(fb, "%d %d %d", &ii, &Dmin[i], &Dmax[i]) != 3) return 2; } fclose(fb);
  uint64_t *Af[3]; size_t nA[3] = {0,0,0};
  for (int f = 0; f < 3; f++) Af[f] = malloc(4000000 * sizeof(uint64_t));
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
  uint64_t *Df[3]; size_t nD[3] = {0,0,0};
  for (int f = 0; f < 3; f++) Df[f] = malloc(1400000 * sizeof(uint64_t));
  static const int fv[3] = {1, 2, 4};
  for (uint64_t y = 0; y < Q; y++)
    for (int f = 0; f < 3; f++)
      if (back((int64_t)y, fv[f], 0)) Df[f][nD[f]++] = y;
  printf("distinct backward residues f=1,2,4: %zu %zu %zu\n", nD[0], nD[1], nD[2]); fflush(stdout);
  /* Pinv mod Q */
  int64_t r0 = (int64_t)Q, r1 = (int64_t)(P % Q), s0 = 0, s1 = 1;
  while (r1) { int64_t qq = r0 / r1, tmp = r0 - qq * r1; r0 = r1; r1 = tmp; tmp = s0 - qq * s1; s0 = s1; s1 = tmp; }
  uint64_t Pinv = (uint64_t)((s0 % (int64_t)Q + (int64_t)Q) % (int64_t)Q);
  if ((u128)Pinv * P % Q != 1) { fprintf(stderr, "Pinv\n"); return 3; }
  const uint64_t TMAX = 1ull << 44;
  size_t cap = 16000000, ns = 0; surv_t *S = malloc(cap * sizeof(surv_t));
  uint64_t joincnt[6] = {0}, s25cnt[6] = {0};
  for (int f = 0; f < 3; f++) {
    uint64_t *G = malloc(nD[f] * sizeof(uint64_t));
    for (size_t i = 0; i < nD[f]; i++) G[i] = (uint64_t)((u128)Pinv * Df[f][i] % Q);
    qsort(G, nD[f], sizeof(uint64_t), cmpu);
    for (size_t ai = 0; ai < nA[f]; ai++) {
      uint64_t r = Af[f][ai], base = (uint64_t)((u128)Pinv * r % Q);
      uint64_t L = (TMAX - r + P - 1) / P;
      for (int pass = 0; pass < 2; pass++) {
        uint64_t s, e;
        if (pass == 0) { s = base; e = base + L < Q ? base + L : Q; }
        else { if (base + L <= Q) break; s = 0; e = base + L - Q; }
        size_t lo_i = 0, hi_i = nD[f];
        while (lo_i < hi_i) { size_t m = (lo_i + hi_i) / 2; if (G[m] < s) lo_i = m + 1; else hi_i = m; }
        for (size_t q = lo_i; q < nD[f] && G[q] < e; q++) {
          uint64_t k = (G[q] + Q - base) % Q, t = r + P * k;
          if (t >= TMAX) continue;
          int bl = 64 - __builtin_clzll(t); int bucket = bl <= 39 ? 0 : bl - 39;
          for (int b = bucket; b < 6; b++) joincnt[b]++;
          uint64_t x = t / fv[f]; int D = f; int ok = 1;
          for (int i = 0; i <= 25; i++) {
            if (D < Dmin[i] || D > Dmax[i]) { ok = 0; break; }
            if (i == 25) break;
            uint64_t y = 3 * x + 1; int e = __builtin_ctzll(y); x = y >> e; D += e;
          }
          if (!ok) continue;
          for (int b = bucket; b < 6; b++) s25cnt[b]++;
          if (ns == cap) { cap *= 2; S = realloc(S, cap * sizeof(surv_t)); }
          S[ns].t = t; S[ns].z = x; S[ns].D = (uint8_t)D; ns++;
        }
      }
    }
    free(G);
  }
  for (int b = 0; b < 6; b++) printf("t<2^%d: joined %llu, at 25 %llu\n", 39 + b, (unsigned long long)joincnt[b], (unsigned long long)s25cnt[b]);
  fflush(stdout);
  /* validation of the t-alone prefix on the first row: full trajectory from T+t */
  FILE *fr = fopen("rows.txt", "r"); uint64_t Arow[400]; int vrow[400], nr = 0;
  while (fscanf(fr, "%llu %d", (unsigned long long*)&Arow[nr], &vrow[nr]) == 2) nr++;
  fclose(fr);
  u128 p43 = 1; for (int i = 0; i < 43; i++) p43 *= 3;
  { u128 T = (u128)Arow[0] << 42; T *= Q; uint64_t bad = 0, checked = 0;
    for (size_t i = 0; i < ns && checked < 2000000; i++) {
      if (S[i].t >= (1ull << vrow[0])) continue;
      int f = 0; uint64_t t = S[i].t; int v2t = __builtin_ctzll(t); int fval = 1 << v2t;
      u128 x = (T + t) / fval; int D = v2t; int ok = 1;
      for (int s = 0; s < 25; s++) { u128 y = 3 * x + 1; int e = 0; while (!(y & 1)) { y >>= 1; e++; } x = y; D += e; if (D > Dmax[s+1] || D < Dmin[s+1]) { ok = 0; break; } }
      u128 x25 = (u128)S[i].z + p43 * Arow[0] * ((u128)1 << (42 - S[i].D));
      if (!ok || D != S[i].D || x != x25) bad++;
      checked++; (void)f;
    }
    printf("prefix validation on row 0: %llu checked, %llu mismatches\n", (unsigned long long)checked, (unsigned long long)bad); fflush(stdout); }
  uint64_t tot25 = 0, tot37 = 0, tot49 = 0, tot150 = 0; int best = -1; uint64_t bestA = 0, bestt = 0;
  for (int j = 0; j < nr; j++) {
    uint64_t lim = 1ull << vrow[j]; uint64_t c25 = 0, c37 = 0, c49 = 0, c150 = 0; int rb = -1;
    for (size_t i = 0; i < ns; i++) {
      if (S[i].t >= lim) continue;
      c25++;
      u128 x = (u128)S[i].z + p43 * Arow[j] * ((u128)1 << (42 - S[i].D)); int D = S[i].D; int last = 25;
      for (int s = 25; s < 150; s++) {
        u128 y = 3 * x + 1; int e = 0; while (!(y & 1)) { y >>= 1; e++; } x = y; D += e;
        if (D < Dmin[s+1] || D > Dmax[s+1]) break;
        last = s + 1;
      }
      if (last >= 37) c37++;
      if (last >= 49) c49++;
      if (last >= 150) c150++;
      if (last > rb) rb = last;
      if (last > best) { best = last; bestA = Arow[j]; bestt = S[i].t; }
    }
    tot25 += c25; tot37 += c37; tot49 += c49; tot150 += c150;
    printf("A=%llu v=%d at25=%llu at37=%llu at49=%llu at150=%llu last=%d\n", (unsigned long long)Arow[j], vrow[j], (unsigned long long)c25, (unsigned long long)c37, (unsigned long long)c49, (unsigned long long)c150, rb);
    fflush(stdout);
  }
  printf("TOTAL at25=%llu at37=%llu at49=%llu at150=%llu latest=%d at A=%llu t=%llu\n", (unsigned long long)tot25, (unsigned long long)tot37, (unsigned long long)tot49, (unsigned long long)tot150, best, (unsigned long long)bestA, (unsigned long long)bestt);
  return 0;
}
