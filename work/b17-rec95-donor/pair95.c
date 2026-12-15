/* B17 record 95 short exception: complete whole-line caller census by the pruned pair search.
   Pandoro107, adapted from work/row30-donor/pairdfs.c (Dingus106).  Shortcut map T(2u)=u, T(2u+1)=3u+2.
   Changes vs pairdfs.c: no residue-family filter (every caller pair is a leaf); OMAX = J0 (straight) / J0-2 (crossed),
   i.e. only integrality of D(w) on the whole line; words up to 192 back-steps (three 64-bit words); KS/OS as arguments;
   slope residue in need() by a 3-adic mulmod (pairdfs.c overflowed there, but only when trits are fixed, E>0);
   optional NOPRUNE (|g| bound off) for the control run.
   Source heads as forms in w: x(w) = X0 + 3^J0 w, y = 3^TB x - G.  Pair (n, m) = (D, 9D-1); state 3^al m = 3^be n - g.
   Straight: (n,m) -> (x,y), end state (0,TB,G).  Crossed: (n,m) -> (y,x), end state (TB,0,-G).  Leaf: state (0,2,1).
   Prune (pairdfs.c header, paper): |g| <= 1.5*(3^be 1.5^Rn + 3^al 1.5^Rm) (+4 slack), Rm - Rn = be - al - 2.
   Price: log2(D1/S1) = k - KS + (OS - o) log2 3 (- 2 log2 3 crossed) exactly for the slopes (S1 = slope of S in w,
   S1 = 2^KS 3^(J0-OS)); leaves and subtrees with log2(D1/S1) > F are cut.
   Usage: pair95 MODE E KMAX F X0 J0 G TB KS OS [NOPRUNE [FAM [SPLITD SPLITP SPLITI]]]
   FAM 0: every caller (OMAX = J0 / J0-2); FAM 1: D = 82 mod 288 (D = 1 mod 9 forces OMAX = J0-2 / J0-4, D = 18 mod 32).
   SPLIT: only the subtrees whose index at depth SPLITD is SPLITI mod SPLITP (to run in parallel pieces).
   Output: S|X k o e word   (word[i] = parity of back-step i from x; '1' = odd step (2a-1)/3). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef __int128 i128; typedef unsigned long long u64;
static u64 X0; static int J0, GG, TB, KS, OS, NOPRUNE = 0;
static int MODE, E, KMAX, OMAX, F; static const double L = 1.5849625007211562;
static u64 nodes = 0, leaves = 0, maxk = 0, capped = 0, hist[200];
static u128 M3, p2m[260], p3[81]; static double d3[81], d15[200];
static char word[200];
typedef struct { u64 a2; u128 a3; int k, o, j, e; } node;
static int FAM = 0; static u64 SPLITD = 0, SPLITP = 1, SPLITI = 0, splitc = 0; static const u64 INV3 = 0xAAAAAAAAAAAAAAABULL, INV9 = 0x8E38E38E38E38E39ULL;
static u128 mulmod(u128 a, u128 b){ u128 r = 0; a %= M3; while(b){ if(b & 1){ r += a; if(r >= M3) r -= M3; } a += a; if(a >= M3) a -= M3; b >>= 1; } return r; }
static int need(node *n, int q, i128 r){
  if(q > 60) return 0;
  u128 rr = (u128)(((r % (i128)p3[q]) + (i128)p3[q]) % (i128)p3[q]);
  while(n->j < q){
    if(n->a3 % p3[n->j] != rr % p3[n->j]) return 0;
    if(n->e >= E) return 0;
    u128 sl = mulmod(p2m[n->k], p3[n->j]); int v0;
    for(v0 = 0; v0 < 3; v0++) if((n->a3 + mulmod(sl, v0)) % p3[n->j + 1] == rr % p3[n->j + 1]) break;
    if(v0 == 3) return 0;
    n->a3 = (n->a3 + mulmod(sl, v0)) % M3; if(n->k < 64) n->a2 += ((u64)v0 << n->k) * (u64)p3[n->j]; n->j++; n->e++;
  }
  return n->a3 % p3[q] == rr;
}
static int EST = 0; static double W = 1, esth[200]; static u64 rng = 88172645463325252ULL;
static u64 xr(void){ rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
typedef struct { node c; int a, b; i128 h; } kid;
static void rec(node n, int al, int be, i128 g){
  kid kids[4]; int nk = 0;
  if(EST) esth[n.k] += W;
  if(SPLITP > 1 && (u64)n.k == SPLITD){ if(splitc++ % SPLITP != SPLITI) return; }
  nodes++; hist[n.k]++; if((u64)n.k > maxk) maxk = n.k;
  double pr = n.k - KS + (OS - n.o) * L - (MODE ? 2 * L : 0);   /* log2(D1/S1) */
  if(pr - (L - 1) * (OMAX - n.o) > F + 0.01) return;
  if(al == 0 && be == 2 && g == 1 && n.k > 0 && pr <= F + 0.01){
    node c = n; int ok = 1; u64 d = MODE ? (c.a2 + 1) * INV9 : c.a2;
    if(FAM == 1) ok = (MODE ? need(&c, 4, 8) : need(&c, 2, 1)) && n.k >= 5 && (d & 31) == 18;
    if(ok){ leaves++; word[n.k] = 0; printf("%c %d %d %d %s\n", MODE ? 'X' : 'S', n.k, n.o, n.e, word); }
  }
  if(n.k == KMAX){ capped++; return; }
  for(int pw = 0; pw < 2; pw++){
    node c = n;
    if(pw == 0){ c.a2 <<= 1; c.a3 = (c.a3 << 1) % M3; }
    else {
      if(c.o >= OMAX) continue;
      if(!need(&c, 1, 2)) continue;
      c.a2 = (2 * c.a2 - 1) * INV3; c.a3 = (2 * c.a3 - 1) / 3; c.j--; c.o++;
    }
    word[c.k] = '0' + pw; c.k++;
    for(int pp = 0; pp < 2; pp++){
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
      if(a2 > 60 || b2 > 60) continue;
      int Rw = OMAX - c.o, Rn, Rm;
      if(MODE == 0){ Rn = Rw; Rm = Rn + (b2 - a2 - 2); } else { Rm = Rw; Rn = Rm - (b2 - a2 - 2); }
      if(Rn < 0 || Rm < 0 || Rn > 190 || Rm > 190) continue;
      if(!NOPRUNE){ double bound = 1.5 * (d3[b2] * d15[Rn] + d3[a2] * d15[Rm]) + 4.0; double ag = (double)(h < 0 ? -h : h); if(ag > bound) continue; }
      node c2 = c;
      if(MODE == 0){ if(a2 >= 1 && !need(&c2, a2, h)) continue; }
      else { if(b2 >= 1 && !need(&c2, b2, -h)) continue; }
      if(EST){ kids[nk].c = c2; kids[nk].a = a2; kids[nk].b = b2; kids[nk].h = h; nk++; } else rec(c2, a2, b2, h);
    }
  }
  if(EST && nk){ int i = xr() % nk; W *= nk; rec(kids[i].c, kids[i].a, kids[i].b, kids[i].h); }
}
int main(int argc, char **argv){
  if(argc < 11){ fprintf(stderr, "usage: pair95 MODE E KMAX F X0 J0 G TB KS OS [NOPRUNE]\n"); return 1; }
  MODE = atoi(argv[1]); E = atoi(argv[2]); KMAX = atoi(argv[3]); F = atoi(argv[4]);
  X0 = strtoull(argv[5], 0, 10); J0 = atoi(argv[6]); GG = atoi(argv[7]); TB = atoi(argv[8]); KS = atoi(argv[9]); OS = atoi(argv[10]);
  if(argc > 11) NOPRUNE = atoi(argv[11]);
  if(argc > 12) FAM = atoi(argv[12]);
  if(argc > 15){ SPLITD = atoi(argv[13]); SPLITP = atoi(argv[14]); SPLITI = atoi(argv[15]); }
  p3[0] = 1; d3[0] = 1; for(int i = 1; i <= 80; i++){ p3[i] = p3[i - 1] * 3; d3[i] = d3[i - 1] * 3; } M3 = p3[80];
  d15[0] = 1; for(int i = 1; i < 200; i++) d15[i] = d15[i - 1] * 1.5;
  p2m[0] = 1; for(int i = 1; i < 260; i++) p2m[i] = (p2m[i - 1] * 2) % M3;
  OMAX = J0 - (MODE == 0 ? 0 : 2) - (FAM == 1 ? 2 : 0) + E; if(KMAX > 195) return 1;
  node n = { X0, (u128)X0, 0, 0, J0, 0 };
  if(getenv("EST")){ EST = atoi(getenv("EST")); for(int p = 0; p < EST; p++){ W = 1; if(MODE == 0) rec(n, 0, TB, GG); else rec(n, TB, 0, -(i128)GG); }
    double tot = 0; for(int i = 0; i <= KMAX; i++){ tot += esth[i] / EST; if(i % 5 == 0 || i == KMAX) fprintf(stderr, "est depth %d nodes %.3g cum %.3g\n", i, esth[i] / EST, tot); } return 0; }
  if(MODE == 0) rec(n, 0, TB, GG); else rec(n, TB, 0, -(i128)GG);
  fprintf(stderr, "FAM %d split %llu/%llu@%llu MODE %d E %d KMAX %d F %d X0 %llu NOPRUNE %d: nodes %llu, callers %llu, deepest clock %llu, cut at KMAX %llu\n", FAM, SPLITI, SPLITP, SPLITD, MODE, E, KMAX, F, X0, NOPRUNE, nodes, leaves, maxk, capped);
  if(getenv("HIST")) for(int i = 0; i <= (int)maxk; i++) fprintf(stderr, "depth %d nodes %llu\n", i, hist[i]);
  return 0;
}
