/* Row-30 donor search (Dingus106, own code; cf. work/kolpakov-b14/donors.c).  Shortcut map T(2u)=u, T(2u+1)=3u+2.
   Source heads (as forms in v, t = 1+2v, source clock 42):  x(v) = X0 + 3^J v,  y(v) = Y0 + 3^JY v,  y = 3^5 x - G.
   Backward DFS over the inverse tree from x: node a(v) = a0 + 2^k 3^j v, T^k(node) = x.  Back-steps: 2a always;
   (2a-1)/3 when a0 = 2 mod 3 (j >= 1), or after fixing one more trit of v (j = 0; e counts fixed trits, e <= E).
   Straight leaf: D = a, D = 1 mod 9, pair (D, 9D-1) -> (x, y).   Crossed leaf: 9D-1 = a, pair (D, 9D-1) -> (y, x).
   The second contact is tested with the pair law (triple.py): state (al, be, g), 3^al m = 3^be n - g, start (0,2,1),
   driven by the known word; straight target (0,5,G), crossed target (5,0,-G).  Constants are tracked mod 2^64 and
   mod 3^80 only (branching and residue filters); exact forms are rebuilt and re-verified by replay30.py.
   Usage: donors30 KMAX E F MODE [NODECAP [X0 J G TB KS OS]]   F = log2 of the price ratio allowed (D < 2^F S): 0 Middle, 35 Carry, 65 Floor
          MODE 0: D = 82 mod 288; 1: companion five (D = 2098 mod 2304); 2: own one (D = 82 mod 576)
   Output: S|X k o e lo hi   (e = trits of v fixed incl. leaf; lo/hi = back-step parities, bit i = back-step i). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128; typedef __int128 i128; typedef unsigned long long u64;
static u64 X0 = 62022513896062ULL; static int J0 = 29, GG = 607, TB = 5, KS = 42 /* source clock */, OS = 19 /* odd steps of S */;
static const double L = 1.5849625007211562;
static int KMAX, E, F, MODE; static u64 NODECAP = ~0ULL, nodes = 0, cand = 0, hits[2], ovf = 0;
static u128 M3, p2m[200], p3[81]; static const u64 INV3 = 0xAAAAAAAAAAAAAAABULL, INV9 = 0x8E38E38E38E38E39ULL;
static double bound;
static int triple(u64 lo, u64 hi, int k, int crossed){
  int al = 0, be = 2; i128 g = 1;
  for(int t = 0; t < k; t++){
    int i = k - 1 - t; int pw = (int)((i < 64 ? lo >> i : hi >> (i - 64)) & 1); int pg = (int)(g & 1);
    int pn = crossed ? (pw ^ pg) : pw, pm = pn ^ pg;
    if(al > 75 || be > 75){ ovf++; return 0; }
    if(!pn && !pm) g >>= 1;
    else if(!pn && pm){ if(al >= 1){ g = (g - (i128)p3[al - 1]) >> 1; al--; } else { g = (3 * g - 1) >> 1; be++; } }
    else if(pn && !pm){ if(be >= 1){ g = (g + (i128)p3[be - 1]) >> 1; be--; } else { g = (3 * g + 1) >> 1; al++; } }
    else g = (3 * g + (i128)p3[be] - (i128)p3[al]) >> 1;
    if(g > ((i128)1 << 122) || g < -((i128)1 << 122)){ ovf++; return 0; }
  }
  return crossed ? (al == TB && be == 0 && g == -GG) : (al == 0 && be == TB && g == GG);
}
static int okclass(u64 d){ if((d & 31) != 18) return 0; if(MODE == 1) return (d & 255) == 50; if(MODE == 2) return (d & 63) == 18; return 1; }
static void rec(u64 a2, u128 a3, int k, int o, int j, int e, u64 lo, u64 hi){
  if(++nodes > NODECAP) return;
  if(k >= 8){
    /* straight */
    if(k + (OS - o) * L <= F + KS + 0.001 && okclass(a2)){
      int el = e, ok = 1;
      if(j >= 2) ok = (int)(a3 % 9) == 1; else if(j == 1){ ok = (int)(a3 % 3) == 1; el = e + 1; } else el = e + 2;
      if(ok && el <= E){ cand++; if(triple(lo, hi, k, 0)){ hits[0]++; printf("S %d %d %d %llu %llu\n", k, o, el, lo, hi); } }
    }
    /* crossed: a = 9D-1 */
    if(k + (OS - 2 - o) * L <= F + KS + 0.001 && okclass((a2 + 1) * INV9)){
      int el = e, ok = 1, jj = j < 4 ? j : 4;
      ok = (a3 % p3[jj]) == (8 % p3[jj]); el = e + (4 - jj);
      if(ok && el <= E){ cand++; if(triple(lo, hi, k, 1)){ hits[1]++; printf("X %d %d %d %llu %llu\n", k, o, el, lo, hi); } }
    }
  }
  if(k == KMAX) return;
  /* prune: even with every remaining step odd (o -> omax) the crossed price bound fails */
  { int omax = J0 - 2 + E; double best = k + (OS - 2 - o) * L - (L - 1) * (omax - o); if(best > F + KS + 0.001) return; }
  u64 nlo = lo, nhi = hi;
  rec(a2 << 1, (a3 << 1) % M3, k + 1, o, j, e, lo, hi);
  if(k < 64) nlo |= 1ULL << k; else nhi |= 1ULL << (k - 64);
  if(j >= 1){ if((int)(a3 % 3) == 2) rec((2 * a2 - 1) * INV3, (2 * a3 - 1) / 3, k + 1, o + 1, j - 1, e, nlo, nhi); }
  else if(e < E){
    int r = (int)(a3 % 3), pk = (int)(p2m[k] % 3), v0 = ((2 - r + 3) % 3) * pk % 3;   /* pk is its own inverse mod 3 */
    u64 b2 = a2 + (k < 64 ? ((u64)v0 << k) : 0); u128 b3 = (a3 + v0 * p2m[k]) % M3;
    rec((2 * b2 - 1) * INV3, (2 * b3 - 1) / 3, k + 1, o + 1, 0, e + 1, nlo, nhi);
  }
}
int main(int argc, char **argv){
  KMAX = atoi(argv[1]); E = atoi(argv[2]); F = atoi(argv[3]); MODE = atoi(argv[4]); if(argc > 5) NODECAP = strtoull(argv[5], 0, 10);
  if(argc > 11){ X0 = strtoull(argv[6], 0, 10); J0 = atoi(argv[7]); GG = atoi(argv[8]); TB = atoi(argv[9]); KS = atoi(argv[10]); OS = atoi(argv[11]); }   /* other sources (validation) */
  p3[0] = 1; for(int i = 1; i <= 80; i++) p3[i] = p3[i - 1] * 3; M3 = p3[80];
  p2m[0] = 1; for(int i = 1; i < 200; i++) p2m[i] = (p2m[i - 1] * 2) % M3;
  if(KMAX > 127) return 1;
  rec(X0, (u128)X0, 0, 0, J0, 0, 0, 0);
  fprintf(stderr, "KMAX %d E %d F %d MODE %d: nodes %llu%s candidates %llu straight %llu crossed %llu overflow %llu\n", KMAX, E, F, MODE, nodes, nodes > NODECAP ? " (CAPPED)" : "", cand, hits[0], hits[1], ovf);
  return 0;
}
