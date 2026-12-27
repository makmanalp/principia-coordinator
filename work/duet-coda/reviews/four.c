/* Coda: independent replay of alfredrossi n-0c599194f5 §§3-4 (own code).
   R_j by brute force over y mod 2^32; H_j by DFS from every residue mod 3^18; single join per width;
   prefix on t alone through date 23, then full __int128 continuation per row through date 200. OpenMP over r. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef unsigned __int128 u128;
static int Imin[219], Imax[219];
#define IMIN(i) Imin[(i)+18]
#define IMAX(i) Imax[(i)+18]
static const uint64_t B = 1ull << 32;
static uint64_t Q, inv2Q;
static uint64_t pow2modQ(int D) { /* 2^D mod Q, D may be negative */
  uint64_t base = D >= 0 ? 2 : inv2Q, r = 1; int e = D >= 0 ? D : -D;
  while (e) { if (e & 1) r = (u128)r * base % Q; base = (u128)base * base % Q; e >>= 1; } return r; }
static uint64_t inv3Q; static uint64_t P2T[100];
/* backward existence: Y = lift at date i+1 (mod Q class), Dn = D_{i+1}; choose D_i in I_i, D_i < Dn, Y = 3*Yi + 2^{D_i} */
static int back(uint64_t Y, int Dn, int i) {
  if (i < -18) return 1;
  for (int D = IMIN(i); D <= IMAX(i) && D < Dn; D++) {
    uint64_t p = P2T[D + 50];
    uint64_t diff = (Y + Q - p) % Q;
    if (diff % 3) continue;          /* need Y == 2^D mod 3 */
    uint64_t Yi = diff / 3;          /* class mod 3^{17-...}: any representative is fine */
    if (back(Yi, D, i - 1)) return 1;
  }
  return 0;
}
static int cmpu(const void *a, const void *b) { uint64_t x = *(const uint64_t*)a, y = *(const uint64_t*)b; return x < y ? -1 : x > y; }
int main(void) {
  Q = 1; for (int i = 0; i < 18; i++) Q *= 3;
  inv2Q = (Q + 1) / 2;
  for (int D = -50; D < 50; D++) P2T[D + 50] = pow2modQ(D);
  FILE *fb = fopen("ibounds.txt", "r"); for (int k = 0; k < 219; k++) { int ii; if (fscanf(fb, "%d %d %d", &ii, &Imin[k], &Imax[k]) != 3) return 2; } fclose(fb);
  uint64_t Arow[120]; int vrow[120], nr = 0; FILE *fr = fopen("rows.txt", "r");
  while (fscanf(fr, "%llu %d", (unsigned long long*)&Arow[nr], &vrow[nr]) == 2) nr++; fclose(fr);
  /* forward sets */
  uint64_t *R[4]; size_t nR[4] = {0}; for (int j = 0; j < 4; j++) R[j] = malloc(45000000ull * 8);
  for (uint64_t y = 1; y < B; y++) {
    int j = __builtin_ctzll(y); if (j > 3) continue;
    uint64_t x = y >> j; int D = j, ok = 1;
    for (int i = 0; i < 18; i++) {
      uint64_t s = 3 * x + 1; int e = __builtin_ctzll(s); D += e; x = s >> e;
      if (D < IMIN(i+1) || D > IMAX(i+1)) { ok = 0; break; }
    }
    if (ok) R[j][nR[j]++] = y;
  }
  printf("#R_j: %zu %zu %zu %zu\n", nR[0], nR[1], nR[2], nR[3]); fflush(stdout);
  /* backward sets */
  uint64_t *H[4]; size_t nH[4] = {0}; for (int j = 0; j < 4; j++) H[j] = malloc(9500000ull * 8);
  #pragma omp parallel for schedule(dynamic, 65536)
  for (uint64_t y = 0; y < Q; y++) {
    for (int j = 0; j < 4; j++) if (back(y, j, -1)) {
      size_t k;
      #pragma omp atomic capture
      k = nH[j]++;
      H[j][k] = y;
    }
  }
  printf("#H_j: %zu %zu %zu %zu\n", nH[0], nH[1], nH[2], nH[3]); fflush(stdout);
  /* B^{-1} mod Q */
  int64_t r0 = (int64_t)Q, r1 = (int64_t)(B % Q), s0 = 0, s1 = 1;
  while (r1) { int64_t qq = r0 / r1, tmp = r0 - qq * r1; r0 = r1; r1 = tmp; tmp = s0 - qq * s1; s0 = s1; s1 = tmp; }
  uint64_t Binv = (uint64_t)((s0 % (int64_t)Q + (int64_t)Q) % (int64_t)Q);
  u128 p41 = 1; for (int i = 0; i < 41; i++) p41 *= 3;   /* 3^23 * 3^18 */
  int ckpt[] = {29,37,45,53,61,69,77,85,93,101,109,117,125,133,141,149,200}; const int NC = 17;
  for (int v = 41; v <= 42; v++) {
    uint64_t W = 1ull << v, KW = W / B;
    int rs[120], nrs = 0; for (int k = 0; k < nr; k++) if (vrow[k] == v) rs[nrs++] = k;
    uint64_t joinc[4] = {0}, pre23 = 0; uint64_t cnt[17] = {0}; int lastmax = -1; uint64_t lastA = 0, lastt = 0;
    for (int j = 0; j < 4; j++) {
      uint64_t *V = malloc(nH[j] * 8);
      for (size_t i = 0; i < nH[j]; i++) V[i] = (uint64_t)((u128)Binv * H[j][i] % Q);
      qsort(V, nH[j], 8, cmpu);
      uint64_t jc = 0, p23 = 0, lc[17] = {0}; int lm = -1; uint64_t la = 0, lt = 0;
      #pragma omp parallel
      {
        uint64_t mjc = 0, mp23 = 0, mc[17] = {0}; int mlm = -1; uint64_t mla = 0, mlt = 0;
        #pragma omp for schedule(dynamic, 4096)
        for (size_t ri = 0; ri < nR[j]; ri++) {
          uint64_t r = R[j][ri], z0 = (uint64_t)((u128)Binv * r % Q);
          for (int pass = 0; pass < 2; pass++) {
            uint64_t s, e;
            if (pass == 0) { s = z0; e = z0 + KW < Q ? z0 + KW : Q; }
            else { if (z0 + KW <= Q) break; s = 0; e = z0 + KW - Q; }
            size_t lo = 0, hi = nH[j];
            while (lo < hi) { size_t m = (lo + hi) / 2; if (V[m] < s) lo = m + 1; else hi = m; }
            for (size_t q = lo; q < nH[j] && V[q] < e; q++) {
              uint64_t k = (V[q] + Q - z0) % Q; uint64_t t = r + k * B;
              mjc++;
              uint64_t x = t >> j; int D = j, ok = 1;
              for (int i = 0; i < 23; i++) { uint64_t s3 = 3 * x + 1; int ee = __builtin_ctzll(s3); D += ee; x = s3 >> ee; if (D < IMIN(i+1) || D > IMAX(i+1)) { ok = 0; break; } }
              if (!ok) continue;
              mp23++;
              for (int a = 0; a < nrs; a++) {
                uint64_t A = Arow[rs[a]];
                u128 X = (u128)x + p41 * A * ((u128)1 << (v - D)); int DD = D, last = 23;
                for (int i = 23; i < 200; i++) {
                  u128 s3 = 3 * X + 1; int ee = 0; while (!(s3 & 1)) { s3 >>= 1; ee++; } X = s3; DD += ee;
                  if (DD < IMIN(i+1) || DD > IMAX(i+1)) break;
                  last = i + 1;
                }
                for (int c = 0; c < NC; c++) if (last >= ckpt[c]) mc[c]++;
                if (last > mlm) { mlm = last; mla = A; mlt = t; }
              }
            }
          }
        }
        #pragma omp critical
        { jc += mjc; p23 += mp23; for (int c = 0; c < NC; c++) lc[c] += mc[c]; if (mlm > lm) { lm = mlm; la = mla; lt = mlt; } }
      }
      free(V);
      joinc[j] = jc; pre23 += p23; for (int c = 0; c < NC; c++) cnt[c] += lc[c];
      if (lm > lastmax) { lastmax = lm; lastA = la; lastt = lt; }
      printf("v=%d j=%d join=%llu prefix23=%llu\n", v, j, (unsigned long long)jc, (unsigned long long)p23); fflush(stdout);
    }
    printf("v=%d checkpoints:", v); for (int c = 0; c < NC; c++) printf(" %d:%llu", ckpt[c], (unsigned long long)cnt[c]);
    printf("\nv=%d last=%d at A=%llu t=%llu\n", v, lastmax, (unsigned long long)lastA, (unsigned long long)lastt); fflush(stdout);
  }
  return 0;
}
