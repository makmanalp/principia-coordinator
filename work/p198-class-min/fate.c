/* Fast version of ref.py (Pandoro198, #412).  Odd map x -> (3x+d)/2^v2(3x+d) in unsigned __int128.
   A value above 2^126 aborts the start (status overflow), so 3x+d < 2^128 always.
   Usage: fate d lo hi cap skip3 [progress_file]
   Prints one line per admissible start (odd, gcd(x,d)=1, optionally x%3!=0):
   start status cycle_min cycle_len mu max_exc steps            (status ok|overflow|cap)          */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef unsigned __int128 u128;
static u128 D; static const u128 LIMIT = ((u128)1) << 126;
static u128 cap, steps, maxexc; static int bad; /* 1 overflow, 2 cap */

static u128 parse(const char *s) { u128 v = 0; while (*s) v = v * 10 + (u128)(*s++ - '0'); return v; }
static void put(u128 v, FILE *f) { char b[48]; int i = 47; b[i] = 0; if (!v) b[--i] = '0';
  while (v) { b[--i] = (char)('0' + (int)(v % 10)); v /= 10; } fputs(b + i, f); }
static inline int ctz128(u128 y) { uint64_t lo = (uint64_t)y; return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(y >> 64)); }
static inline u128 f(u128 x) {
  if (bad) return x;
  if (++steps > cap) { bad = 2; return x; }
  u128 y = 3 * x + D; y >>= ctz128(y);
  if (y > LIMIT) { bad = 1; return x; }
  return y;
}
static u128 gcd(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }

int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: fate d lo hi cap skip3 [progress]\n"); return 2; }
  D = parse(argv[1]); u128 lo = parse(argv[2]), hi = parse(argv[3]); cap = parse(argv[4]); int skip3 = atoi(argv[5]);
  const char *prog = argc > 6 ? argv[6] : NULL;
  setvbuf(stdout, NULL, _IOLBF, 0);
  for (u128 x0 = lo | 1; x0 <= hi; x0 += 2) {
    if (gcd(x0, D) != 1 || (skip3 && x0 % 3 == 0)) continue;
    steps = 0; bad = 0; maxexc = x0;
    u128 power = 1, lam = 1, tort = x0, hare = f(x0), mu = 0, cmin = 0;
    if (hare > maxexc) maxexc = hare;
    while (!bad && tort != hare) {
      if (power == lam) { tort = hare; power *= 2; lam = 0; }
      hare = f(hare); if (hare > maxexc) maxexc = hare; lam++;
    }
    if (!bad) {
      tort = hare = x0;
      for (u128 i = 0; i < lam; i++) hare = f(hare);
      while (!bad && tort != hare) { tort = f(tort); hare = f(hare); mu++; }
      cmin = tort; u128 y = tort;
      for (u128 i = 1; i < lam && !bad; i++) { y = f(y); if (y < cmin) cmin = y; }
    }
    put(x0, stdout);
    if (bad) { printf(" %s - - - ", bad == 1 ? "overflow" : "cap"); put(maxexc, stdout); putchar(' '); put(steps, stdout); putchar('\n'); }
    else { printf(" ok "); put(cmin, stdout); putchar(' '); put(lam, stdout); putchar(' '); put(mu, stdout); putchar(' ');
      put(maxexc, stdout); putchar(' '); put(steps, stdout); putchar('\n'); }
    if (prog) { FILE *p = fopen(prog, "w"); if (p) { fprintf(p, "%ld last ", (long)time(NULL)); put(x0, p); fputc('\n', p); fclose(p); } }
  }
  return 0;
}
