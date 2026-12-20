/* tail.c (Pandoro206, backlog #423): orbit minimum (terminal) and cycle of starts in the world
   x -> (3x + d) / 2^{v2(3x+d)}, d > 0 odd.  Exact unsigned __int128; a value above 2^126 aborts the start.
   Per start x0 (odd): Brent's cycle detection; the hare walks every orbit point in order, so the orbit
   minimum Sigma(x0) = min over the whole rho (start included) and the first-drop index (first i >= 1 with
   x_i < x0, -1 if none) are exact.  Cycle minimum: a walk of lam steps from the meeting point.
   Mode 'term': stop at the first drop (Sigma not computed then: printed as '-' , cycle '-').
   Start lists: 'range lo hi' (every odd admissible x in [lo,hi]) or 'sample k n seed' (n uniform odd
   admissible x in [2^(k-1), 2^k), splitmix64).  Admissible: odd and prime to d (gcd).
   Output per start: x status first_drop sigma cycle_min lam steps
   Usage: tail d full|term range lo hi | tail d full|term sample k n seed   [cap]                  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static u128 D; static const u128 LIMIT = ((u128)1) << 126;
static u128 parse(const char *s) { u128 v = 0; while (*s) v = v * 10 + (u128)(*s++ - '0'); return v; }
static void put(u128 v) { char b[48]; int i = 47; b[i] = 0; if (!v) b[--i] = '0';
  while (v) { b[--i] = (char)('0' + (int)(v % 10)); v /= 10; } fputs(b + i, stdout); }
static inline int ctz128(u128 y) { uint64_t lo = (uint64_t)y; return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(y >> 64)); }
static u128 gcd(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }
static uint64_t sm; static uint64_t rnd(void) { uint64_t z = (sm += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static int term_mode; static uint64_t cap = 400000000ULL;

static void one(u128 x0) {
  uint64_t steps = 0; long long fd = -1; u128 mn = x0; const char *st = "ok";
  u128 tort = x0, hare = x0; uint64_t power = 1, lam = 0;
  for (;;) {
    u128 y = 3 * hare + D; y >>= ctz128(y);
    if (y > LIMIT) { st = "overflow"; break; }
    hare = y; steps++; lam++;
    if (hare < mn) mn = hare;
    if (fd < 0 && hare < x0) { fd = (long long)steps; if (term_mode) { st = "drop"; break; } }
    if (hare == tort) break;
    if (steps > cap) { st = "cap"; break; }
    if (power == lam) { tort = hare; power <<= 1; lam = 0; }
  }
  put(x0); printf(" %s %lld ", st, fd);
  if (strcmp(st, "ok") != 0) { printf("- - - %llu\n", (unsigned long long)steps); return; }
  u128 c = hare, cm = hare;
  for (uint64_t i = 0; i < lam; i++) { u128 y = 3 * c + D; y >>= ctz128(y); c = y; if (c < cm) cm = c; }
  put(mn); putchar(' '); put(cm); printf(" %llu %llu\n", (unsigned long long)lam, (unsigned long long)steps);
}
static int adm(u128 x) { return (x & 1) && gcd(x, D) == 1; }
int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage, see header\n"); return 2; }
  D = parse(argv[1]); term_mode = !strcmp(argv[2], "term");
  setvbuf(stdout, NULL, _IOLBF, 0);
  if (!strcmp(argv[3], "range")) {
    u128 lo = parse(argv[4]), hi = parse(argv[5]); if (argc > 6) cap = strtoull(argv[6], 0, 10);
    for (u128 x = lo | 1; x <= hi; x += 2) if (adm(x)) one(x);
  } else {
    int k = atoi(argv[4]); long n = atol(argv[5]); sm = strtoull(argv[6], 0, 10); if (argc > 7) cap = strtoull(argv[7], 0, 10);
    u128 base = ((u128)1) << (k - 1); u128 mask = base - 1;
    for (long i = 0; i < n;) {
      u128 r = (((u128)rnd() << 64) | rnd()) & mask; u128 x = base | r | 1;
      if (!adm(x)) continue; one(x); i++;
    }
  }
  return 0;
}
