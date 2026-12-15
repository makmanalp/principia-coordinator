/* Row-30 donor census by a pruned pair search (Dingus106, own code).  Shortcut map T(2u)=u, T(2u+1)=3u+2.
   Source heads as forms in v (t = 1+2v, source clock 42): x(v) = X0 + 3^J v, y = 3^TB x - G.
   A caller pair (n, m) = (D, 9D-1) satisfies 3^al m = 3^be n - g with min(al,be)=0 along a common clock (triple.py),
   start (0,2,1).  Straight: (n,m) -> (x,y), end state (0,TB,G).  Crossed: (n,m) -> (y,x), end state (TB,0,-G).
   Backward DFS from the end: the arm that reaches x is tracked as a form node(v) = a0 + 2^k 3^j v (constants mod 2^64 and
   mod 3^80), the other arm only through the state.  Each back-step picks the two parities; the state has one predecessor.
   Prune (rigorous, see README): with Rn, Rm the largest numbers of odd steps still available to n and m before the node,
       |g| <= 1.5 * (3^be * 1.5^Rn + 3^al * 1.5^Rm),     Rm - Rn = be - al - 2 at every node,
   because 3^al m / (3^be n) changes per step only by factors (1 + 1/(3m)) and 1/(1 + 1/(3n)).
   A leaf is a node with state (0,2,1): then m = 9n - 1 exactly.  E = number of trits of v that may be fixed (0: whole line).
   Usage: pairdfs MODE(0 straight,1 crossed) E KMAX [F [FAM [X0 J G TB]]]   F: price bound D < 2^F S (999 none; row-30 source only);
          FAM 0 row 314, 1 companion five, 2 own one     Output: S|X k o e Dmod2304 lo hi  (row 314 leaves only) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128; typedef __int128 i128; typedef unsigned long long u64;
static u64 X0 = 62022513896062ULL; static int J0 = 29, GG = 607, TB = 5;
static int MODE, E, KMAX, OMAX, F = 999, FAM = 0, KS = 42, OS = 19; static const double L = 1.5849625007211562; static u64 nodes = 0, leaves = 0, row = 0, maxk = 0, capped = 0;
static u128 M3, p2m[260], p3[81]; static double d3[81], d15[200];
static const u64 INV3 = 0xAAAAAAAAAAAAAAABULL, INV9 = 0x8E38E38E38E38E39ULL;
typedef struct { u64 a2; u128 a3; int k, o, j, e; u64 lo, hi; } node;
/* make node = r (mod 3^q) for every v of the class, fixing trits of v if needed; 0 = impossible */
static int need(node *n, int q, i128 r){
  if(q > 60) return 0;
  u128 rr = (u128)(((r % (i128)p3[q]) + (i128)p3[q]) % (i128)p3[q]);
  while(n->j < q){
    if(n->a3 % p3[n->j] != rr % p3[n->j]) return 0;
    if(n->e >= E) return 0;
    int v0; for(v0 = 0; v0 < 3; v0++) if((n->a3 + v0 * ((p2m[n->k] * p3[n->j]) % M3)) % p3[n->j + 1] == rr % p3[n->j + 1]) break;
    if(v0 == 3) return 0;
    n->a3 = (n->a3 + v0 * ((p2m[n->k] * p3[n->j]) % M3)) % M3; if(n->k < 64) n->a2 += ((u64)v0 << n->k) * (u64)p3[n->j];
    n->j++; n->e++;
  }
  return n->a3 % p3[q] == rr;
}
static int fam(u64 d){ return FAM == 1 ? (d & 255) == 50 : FAM == 2 ? (d & 63) == 18 : (d & 31) == 18; }
static void rec(node n, int al, int be, i128 g){
  nodes++; if((u64)n.k > maxk) maxk = n.k;
  double pr = n.k + (OS - n.o) * L - (MODE ? 2 * L : 0);        /* log2(D/S) + KS, up to 1e-9 */
  if(pr - (L - 1) * (OMAX - n.o) > F + KS + 0.01) return;        /* price bound D < 2^F S unreachable even if all further steps are odd */
  if(al == 0 && be == 2 && g == 1 && n.k > 0 && pr <= F + KS + 0.01){
    node c = n; leaves++;
    if(MODE == 0){ if(need(&c, 2, 1) && fam(c.a2)){ row++; printf("S %d %d %d %llu %llu %llu\n", c.k, c.o, c.e, (c.a2 & 255) + 0ULL, c.lo, c.hi); } }
    else { if(need(&c, 4, 8) && fam((c.a2 + 1) * INV9)){ row++; printf("X %d %d %d %llu %llu %llu\n", c.k, c.o, c.e, ((c.a2 + 1) * INV9) & 255, c.lo, c.hi); } }
  }
  if(n.k == KMAX){ capped++; return; }
  for(int pw = 0; pw < 2; pw++){            /* back-step parity of the tracked arm */
    node c = n;
    if(pw == 0){ c.a2 <<= 1; c.a3 = (c.a3 << 1) % M3; c.k++; }
    else {
      if(c.o >= OMAX) continue;
      if(!need(&c, 1, 2)) continue;          /* constant 2 mod 3 with a trit of slope: (2a-1)/3 is a form */
      c.a2 = (2 * c.a2 - 1) * INV3; c.a3 = (2 * c.a3 - 1) / 3; c.j--; c.o++;
      if(c.k < 64) c.lo |= 1ULL << c.k; else c.hi |= 1ULL << (c.k - 64);
      c.k++;
    }
    for(int pp = 0; pp < 2; pp++){          /* back-step parity of the partner arm */
      int pn = MODE == 0 ? pw : pp, pm = MODE == 0 ? pp : pw; int a2, b2; i128 h;
      if(!pn && !pm){ a2 = al; b2 = be; h = 2 * g; }
      else if(!pn && pm){
        if(al >= 1 || be == 0){ a2 = al + 1; b2 = be; h = 2 * g + (i128)p3[al]; }
        else { i128 t = 2 * g + 1; if(t % 3) continue; a2 = 0; b2 = be - 1; h = t / 3; }
        if(!(h & 1)) continue;
      } else if(pn && !pm){
        if(al == 0){ a2 = 0; b2 = be + 1; h = 2 * g - (i128)p3[be]; }
        else { i128 t = 2 * g - 1; if(t % 3) continue; a2 = al - 1; b2 = 0; h = t / 3; }
        if(!(h & 1)) continue;
      } else { i128 t = 2 * g - (i128)p3[be] + (i128)p3[al]; if(t % 3) continue; a2 = al; b2 = be; h = t / 3; if(h & 1) continue; }
      if(a2 > 60 || b2 > 60) continue;       /* cannot happen inside the budget test below */
      /* odd-step budgets before this node: tracked arm has OMAX - o left; Rm - Rn = b2 - a2 - 2 */
      int Rw = OMAX - c.o, Rn, Rm;
      if(MODE == 0){ Rn = Rw; Rm = Rn + (b2 - a2 - 2); } else { Rm = Rw; Rn = Rm - (b2 - a2 - 2); }
      if(Rn < 0 || Rm < 0 || Rn > 190 || Rm > 190) continue;
      double bound = 1.5 * (d3[b2] * d15[Rn] + d3[a2] * d15[Rm]) + 4.0; double ag = (double)(h < 0 ? -h : h);
      if(ag > bound) continue;
      node c2 = c;                           /* the partner must be an integer form */
      if(MODE == 0){ if(a2 >= 1 && !need(&c2, a2, h)) continue; }
      else { if(b2 >= 1 && !need(&c2, b2, -h)) continue; }
      rec(c2, a2, b2, h);
    }
  }
}
int main(int argc, char **argv){
  MODE = atoi(argv[1]); E = atoi(argv[2]); KMAX = atoi(argv[3]);
  if(argc > 4) F = atoi(argv[4]); if(argc > 5) FAM = atoi(argv[5]);
  if(argc > 9){ X0 = strtoull(argv[6], 0, 10); J0 = atoi(argv[7]); GG = atoi(argv[8]); TB = atoi(argv[9]); }
  p3[0] = 1; d3[0] = 1; for(int i = 1; i <= 80; i++){ p3[i] = p3[i - 1] * 3; d3[i] = d3[i - 1] * 3; } M3 = p3[80];
  d15[0] = 1; for(int i = 1; i < 200; i++) d15[i] = d15[i - 1] * 1.5;
  p2m[0] = 1; for(int i = 1; i < 260; i++) p2m[i] = (p2m[i - 1] * 2) % M3;
  OMAX = J0 - (MODE == 0 ? 2 : 4) + E; if(KMAX > 127) return 1;
  node n = { X0, (u128)X0, 0, 0, J0, 0, 0, 0 };
  if(MODE == 0) rec(n, 0, TB, GG); else rec(n, TB, 0, -(i128)GG);
  fprintf(stderr, "MODE %d E %d KMAX %d F %d FAM %d: nodes %llu, callers (state (0,2,1)) %llu, on row 314 %llu, deepest clock %llu, cut at KMAX %llu\n", MODE, E, KMAX, F, FAM, nodes, leaves, row, maxk, capped);
  return 0;
}
