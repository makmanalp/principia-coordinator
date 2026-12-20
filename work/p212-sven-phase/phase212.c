// Pandoro212: independent replay of the lag-window miss counts of n-a41988e335.
// Written from the statement, not from the author's code.
// World T_b(n) = n/2 (n even), (3n+b)/2 (n odd), b in {1,-1,5}.
// Rows t in [2^k, 2^(k+1)), x = 3t+cx, y = 3x+off. Strict: 1+O_i(y)-O_i(x) > 0, i=1..k.
// For every strict row: run both arms until both sit on a known cycle (exact 128-bit),
// record D_A(J) for A = {0..r-1}, r in RLIST, at J in {J(z)}, 5k, and infinity.
// "sep" = rows with T^i x != T^i y for all i < min(entry_x, entry_y).
// usage: phase212 b cx off k
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 U;
#define TABMAX (1 << 18)
#define CAP 6000
static int b;
static short cyc_of[TABMAX];   // 0 = not on a cycle, else cycle id (1-based)
static short pos_of[TABMAX];
static int ncyc, per[64], cmin[64];
static U step(U n) { return (n & 1) ? (3 * n + (U)(__int128)b) / 2 : n / 2; }
static void find_cycles(void) {
  for (int n0 = 1; n0 < 20000; n0++) {
    U n = n0;
    for (int i = 0; i < 20000; i++) n = step(n);
    if (n >= TABMAX) { fprintf(stderr, "big %d\n", n0); exit(2); }
    if (cyc_of[(int)n]) continue;
    // walk the cycle, find min
    U m = n, w = step(n); int l = 1;
    while (w != n) { if (w < m) m = w; w = step(w); l++; if (w >= TABMAX) exit(3); }
    ncyc++; per[ncyc] = l; cmin[ncyc] = (int)m;
    w = m;
    for (int j = 0; j < l; j++) { cyc_of[(int)w] = ncyc; pos_of[(int)w] = j; w = step(w); }
  }
}
#define NR 8
static const int RLIST[NR] = {1, 2, 3, 4, 5, 10, 11, 12};
#define NZ 7
static const double ZLIST[NZ] = {-1.0, -0.5, 0.0, 0.5, 1.0, 1.5, 2.0};
static U X[CAP + 20], Y[CAP + 20];
int main(int argc, char **argv) {
  b = atoi(argv[1]); int cx = atoi(argv[2]); int off = atoi(argv[3]); int k = atoi(argv[4]);
  find_cycles();
  printf("world b=%d cx=%d off=%d k=%d ncyc=%d cycles:", b, cx, off, k, ncyc);
  for (int c = 1; c <= ncyc; c++) printf(" %d/%d", cmin[c], per[c]);
  printf("\n");
  double d = 2 - log2(3.0), th = log2(3.0) / d;
  int N = 0; { U v = 1, w = (U)1 << k; while (4 * v <= 3 * w) { v *= 4; w *= 3; N++; } }
  int JL[NZ + 1];
  for (int i = 0; i < NZ; i++) JL[i] = 2 * N + (int)floor(2 * th * sqrt((double)N) * ZLIST[i]);
  JL[NZ] = 5 * k;
  long long strict = 0, sep = 0, timeout = 0, ovf = 0;
  static long long D[NZ + 1][NR], Dinf[NR], DinfSep[NR];
  static long long joint[64][64], jointAll[64][64], phase[64][64];  // phase[c][delta]
  long long sameSep[64];
  memset(sameSep, 0, sizeof sameSep);
  U lim = ((U)1 << 120);
  for (long long t = 1LL << k; t < (2LL << k); t++) {
    U x = 3 * (U)t + cx, y = 3 * x + (U)(__int128)off;
    int gap = 1, ok = 1;
    for (int i = 0; i < k; i++) {
      gap += (int)(y & 1) - (int)(x & 1);
      if (gap <= 0) { ok = 0; break; }
      x = step(x); y = step(y);
    }
    if (!ok) continue;
    strict++;
    // trajectories from clock k
    int ex = -1, ey = -1, i = k, n = 0, bad = 0;
    int need = 13; for (int zi = 0; zi <= NZ; zi++) if (JL[zi] + 13 > need) need = JL[zi] + 13;
    while (1) {
      X[n] = x; Y[n] = y;
      if (ex < 0 && x < TABMAX && cyc_of[(int)x]) ex = i;
      if (ey < 0 && y < TABMAX && cyc_of[(int)y]) ey = i;
      if (ex >= 0 && ey >= 0 && i >= need) break;
      if (n >= CAP) { bad = 1; timeout++; break; }
      if (x > lim || y > lim) { bad = 1; ovf++; break; }
      x = step(x); y = step(y); i++; n++;
    }
    if (bad) continue;
    int last = i;  // X[last-k] stored
#define VX(J) (X[(J) - k])
    // value at clock J for J<=last from arrays, else periodic
    int cxid = cyc_of[(int)VX(ex)], cyid = cyc_of[(int)Y[ey - k]];
    int px = pos_of[(int)VX(ex)], py = pos_of[(int)Y[ey - k]];
    // finite clocks
    for (int zi = 0; zi <= NZ; zi++) {
      int J = JL[zi];
      for (int ri = 0; ri < NR; ri++) {
        int r = RLIST[ri], hit = 0;
        for (int a = 0; a < r && !hit; a++) {
          int Ja = J + a;
          if (Ja > last) { fprintf(stderr, "beyond store\n"); exit(4); }
          if (VX(J) == Y[Ja - k]) hit = 1;
        }
        if (!hit) D[zi][ri]++;
      }
    }
    // infinity: delta = (px - ex) - (py - ey) mod l
    int same = cxid == cyid;
    int del = -1;
    if (same) { int l = per[cxid]; del = (((px - ex) - (py - ey)) % l + l) % l; }
    int m0 = ex < ey ? ex : ey, issep = 1;
    for (int j = k; j < m0; j++) if (X[j - k] == Y[j - k]) { issep = 0; break; }
    jointAll[cxid][cyid]++;
    if (issep) { sep++; joint[cxid][cyid]++; if (same) { phase[cxid][del]++; sameSep[cxid]++; } }
    for (int ri = 0; ri < NR; ri++) {
      int r = RLIST[ri], miss = 1;
      if (same) { int l = per[cxid]; for (int a = 0; a < r; a++) if (a % l == del) miss = 0; }
      // y lagged by a: T^J x = T^(J+a) y  <=> pos_x - pos_y(J+a) = 0 <=> del == a mod l
      if (miss) { Dinf[ri]++; if (issep) DinfSep[ri]++; }
    }
  }
  printf("N=%d strict=%lld sep=%lld timeout=%lld ovf=%lld\n", N, strict, sep, timeout, ovf);
  double sc = sqrt((double)k) / (double)(1LL << k);
  printf("Jlist:"); for (int zi = 0; zi <= NZ; zi++) printf(" %d", JL[zi]); printf("\n");
  for (int ri = 0; ri < NR; ri++) {
    printf("r=%d D:", RLIST[ri]);
    for (int zi = 0; zi <= NZ; zi++) printf(" %lld", D[zi][ri]);
    printf(" inf %lld infsep %lld\n", Dinf[ri], DinfSep[ri]);
  }
  printf("scale %.9g\n", sc);
  for (int c = 1; c <= ncyc; c++) for (int e = 1; e <= ncyc; e++)
    if (jointAll[c][e]) printf("joint %d %d all %lld sep %lld\n", cmin[c], cmin[e], jointAll[c][e], joint[c][e]);
  for (int c = 1; c <= ncyc; c++) if (sameSep[c]) {
    printf("phase %d/%d:", cmin[c], per[c]);
    for (int j = 0; j < per[c]; j++) printf(" %lld", phase[c][j]);
    printf("\n");
  }
  return 0;
}
