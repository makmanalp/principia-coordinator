/* ./p affine pairs: pruned backward pair search (C core).  Adapted from work/row30-donor/pairdfs.c (Dingus106) and
   work/b17-rec95-donor/pair95.c (Pandoro107); whole-line only (no trit fixing).  Map T(2u)=u, T(2u+1)=3u+2.
   Callers D(w) with T^K D = x, T^K(9D-1) = y (straight) or the reverse (crossed), x = X0 + X1 w, y = 3^TB x - G.
   Pair law 3^al m = 3^be n - g, start (0,TB,G) (crossed (TB,0,-G)), leaf state (0,2,1).  Prune (rigorous):
   |g| <= 1.5 (3^be 1.5^Rn + 3^al 1.5^Rm) + 4,  Rm - Rn = be - al - 2.
   Args: MODE KMAX F X0LO X0M3 J0 G TB PR0 OMAXDROP BUDGET RESBITS RES R3B R3
     F double: price bound log2(D1/S1) <= F; pr = k + PR0 - o log2 3 (- 2 log2 3 crossed), PR0 = log2(X1/S1);
     X0LO = X0 mod 2^64, X0M3 = X0 mod 3^80 (decimal); J0 = v3(X1) (<= 60); OMAX = J0 (crossed J0-2) - OMAXDROP;
     BUDGET: node budget (0 none); RESBITS/RES, R3B/R3: keep callers with D = RES mod 2^RESBITS and D = R3 mod 3^R3B (constant on the line: needs
     clock >= RESBITS and the D slope divisible by 3^R3B).
   stdout: "S|X k o word" per caller; stderr: one JSON summary line. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128; typedef __int128 i128; typedef unsigned long long u64;
static int J0, TB, MODE, KMAX, OMAX, RESB = 0, R3B = 0; static u64 R3 = 0; static double F, PR0; static u64 RES = 0, BUDGET = 0;
static const double L = 1.5849625007211562;
static u64 nodes = 0, leaves = 0, maxk = 0, capped = 0, frontier = 0; static int stop = 0;
static u128 M3, p3[81]; static double d3[81], d15[200]; static char word[200]; static i128 GG;
static const u64 INV3 = 0xAAAAAAAAAAAAAAABULL, INV9 = 0x8E38E38E38E38E39ULL;
typedef struct { u64 a2; u128 a3; int k, o, j; } node;
typedef struct { node c; int a, b; i128 h; int pw, pp; } kid;
static int top_n = 0, top_state[4], top_pw[4], top_pp[4];
static int ok3(node *n, int q, i128 r){      /* node = r mod 3^q on the whole line? (needs slope divisible by 3^q) */
  if(q > 60 || n->j < q) return 0;
  u128 rr = (u128)(((r % (i128)p3[q]) + (i128)p3[q]) % (i128)p3[q]);
  return n->a3 % p3[q] == rr;
}
/* returns 0 finished, 1 untouched (budget hit at entry), 2 partial */
static int rec(node n, int al, int be, i128 g, int depth){
  if(stop || (BUDGET && nodes >= BUDGET)){ stop = 1; return 1; }
  nodes++; if((u64)n.k > maxk) maxk = n.k;
  double pr = n.k + PR0 - n.o * L - (MODE ? 2 * L : 0);
  if(pr - (L - 1) * (OMAX - n.o) > F + 0.01) return 0;
  if(al == 0 && be == 2 && g == 1 && n.k > 0 && pr <= F + 0.01){
    u64 d = MODE ? (n.a2 + 1) * INV9 : n.a2; int ok = 1;
    if(RESB) ok = n.k >= RESB && (d & ((1ULL << RESB) - 1)) == RES;
    if(ok && R3B){
      int jd = n.j - (MODE ? 2 : 0); u128 d3v = MODE ? (n.a3 + 1) / 9 : n.a3;
      if(MODE && (n.a3 + 1) % 9) ok = 0;
      ok = ok && jd >= R3B && d3v % p3[R3B] == R3;
    }
    if(ok){ leaves++; word[n.k] = 0; printf("%c %d %d %s\n", MODE ? 'X' : 'S', n.k, n.o, word); }
  }
  if(n.k == KMAX){ capped++; return 0; }
  kid kids[4]; int nk = 0;
  for(int pw = 0; pw < 2; pw++){
    node c = n;
    if(pw == 0){ c.a2 <<= 1; c.a3 = (c.a3 << 1) % M3; }
    else {
      if(c.o >= OMAX) continue;
      if(!ok3(&c, 1, 2)) continue;
      c.a2 = (2 * c.a2 - 1) * INV3; c.a3 = (2 * c.a3 - 1) / 3; c.j--; c.o++;
    }
    c.k++;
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
      double bound = 1.5 * (d3[b2] * d15[Rn] + d3[a2] * d15[Rm]) + 4.0; double ag = (double)(h < 0 ? -h : h);
      if(ag > bound) continue;
      if(MODE == 0){ if(a2 >= 1 && !ok3(&c, a2, h)) continue; }
      else { if(b2 >= 1 && !ok3(&c, b2, -h)) continue; }
      kids[nk].c = c; kids[nk].a = a2; kids[nk].b = b2; kids[nk].h = h; kids[nk].pw = pw; kids[nk].pp = pp; nk++;
    }
  }
  if(depth == 0){ top_n = nk; for(int i = 0; i < nk; i++){ top_state[i] = 1; top_pw[i] = kids[i].pw; top_pp[i] = kids[i].pp; } }
  for(int i = 0; i < nk; i++){
    word[n.k] = '0' + kids[i].pw;
    int r = rec(kids[i].c, kids[i].a, kids[i].b, kids[i].h, depth + 1);
    if(depth == 0) top_state[i] = r == 0 ? 0 : r == 1 ? 1 : 2;
    if(r){ if(r == 1) frontier++; frontier += nk - i - 1; if(depth == 0) for(int j = i + 1; j < nk; j++) top_state[j] = 1; return 2; }
  }
  return 0;
}
static i128 parse128(const char *s){ int neg = 0; i128 v = 0; if(*s == '-'){ neg = 1; s++; } for(; *s; s++) v = v * 10 + (*s - '0'); return neg ? -v : v; }
static u128 parseu128(const char *s){ u128 v = 0; for(; *s; s++) v = v * 10 + (*s - '0'); return v; }
int main(int argc, char **argv){
  if(argc < 16){ fprintf(stderr, "usage: pairs MODE KMAX F X0LO X0M3 J0 G TB PR0 OMAXDROP BUDGET RESBITS RES R3B R3\n"); return 1; }
  MODE = atoi(argv[1]); KMAX = atoi(argv[2]); F = atof(argv[3]); u64 x0 = strtoull(argv[4], 0, 10); u128 x3 = parseu128(argv[5]);
  J0 = atoi(argv[6]); GG = parse128(argv[7]); TB = atoi(argv[8]); PR0 = atof(argv[9]); int drop = atoi(argv[10]);
  BUDGET = strtoull(argv[11], 0, 10); RESB = atoi(argv[12]); RES = strtoull(argv[13], 0, 10); R3B = atoi(argv[14]); R3 = strtoull(argv[15], 0, 10);
  if(KMAX > 190 || J0 > 60 || J0 < 2 || TB > 59 || RESB > 63 || R3B > 30) return 1;
  p3[0] = 1; d3[0] = 1; for(int i = 1; i <= 80; i++){ p3[i] = p3[i - 1] * 3; d3[i] = d3[i - 1] * 3; } M3 = p3[80];
  d15[0] = 1; for(int i = 1; i < 200; i++) d15[i] = d15[i - 1] * 1.5;
  OMAX = J0 - (MODE ? 2 : 0) - drop;
  node n = { x0, x3 % M3, 0, 0, J0 };
  int r = MODE == 0 ? rec(n, 0, TB, GG, 0) : rec(n, TB, 0, -GG, 0);
  if(r == 1) frontier++;
  fprintf(stderr, "{\"nodes\": %llu, \"callers\": %llu, \"deepest_clock\": %llu, \"cut_at_K\": %llu, \"budget_hit\": %d, \"frontier\": %llu, \"top\": [", nodes, leaves, maxk, capped, stop, frontier);
  for(int i = 0; i < top_n; i++) fprintf(stderr, "%s{\"pw\": %d, \"pp\": %d, \"status\": \"%s\"}", i ? ", " : "", top_pw[i], top_pp[i], top_state[i] == 0 ? "finished" : top_state[i] == 1 ? "untouched" : "partial");
  fprintf(stderr, "]}\n");
  return 0;
}
