/* fate_dp: same per-start output as fate.c (exact cycle_min, cycle_len, mu, max_exc), accelerated by
   remembering earlier orbits (Pandoro198, #412).
   Memory: a hash table of known points.  Known points are (a) "distinguished points" (DPs) of earlier
   tails, x with hash(x) < 2^(64-K), stored with dist = odd steps to the cycle entry and mx = largest value
   from that point on (tail rest plus whole cycle), and (b) every point of every cycle found (dist 0,
   mx = cycle max), for cycles of length <= CYCSTORE.
   Per start: walk x0, f(x0), ...; stop at the first known point p (index j): mu = j + dist(p),
   max_exc = max(walk max over 0..j, mx(p)).  In parallel Brent's tortoise watches for a cycle that holds no
   known point; then the cycle is new (or long): standard Brent phases 2-3 give mu, lam and the minimum.
   Then the start's own tail DPs are inserted (a re-walk of the tail with exact suffix maxima).
   Usage: fate_dp d lo hi cap skip3 K [progress_file [deadline_seconds [max_entries]]]          output columns as fate.c, plus a last column
   'how' = hit | brent.  Overflow (> 2^126) and cap starts insert nothing.                                     */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef unsigned __int128 u128;
static u128 D; static const u128 LIMIT = ((u128)1) << 126;
static uint64_t cap, steps; static int bad; static int K; static uint64_t DPT;
#define CYCSTORE 4000000ULL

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
static inline uint64_t h64(u128 x) { uint64_t a = (uint64_t)x ^ ((uint64_t)(x >> 64) * 0xC2B2AE3D27D4EB4FULL); return a * 0x9E3779B97F4A7C15ULL; }
static inline int isdp(u128 x) { return h64(x) < DPT; }
static u128 gcd(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }

typedef struct { u128 key, mx; uint64_t dist; uint32_t cid; } Ent;
static Ent *tab; static uint64_t tsize, tcount;
static Ent *lookup(u128 x) { uint64_t i = (h64(x) * 0xD6E8FEB86659FD93ULL) >> 17 & (tsize - 1);
  /* slot from an independent mix; linear probing */
  for (;;) { if (tab[i].key == 0) return NULL; if (tab[i].key == x) return &tab[i]; i = (i + 1) & (tsize - 1); } }
static void insert(u128 x, u128 mx, uint64_t dist, uint32_t cid);
static void grow(void) { Ent *old = tab; uint64_t os = tsize; tsize *= 2; tab = calloc(tsize, sizeof(Ent)); tcount = 0;
  if (!tab) { fprintf(stderr, "oom\n"); exit(3); }
  for (uint64_t i = 0; i < os; i++) if (old[i].key) insert(old[i].key, old[i].mx, old[i].dist, old[i].cid); free(old); }
static uint64_t MAXENT = 1ULL << 23; /* main table cap (~0.8 GB); past it nothing new is remembered */
static void insert(u128 x, u128 mx, uint64_t dist, uint32_t cid) {
  if (tcount >= MAXENT) return;
  if (2 * (tcount + 1) > tsize) grow();
  uint64_t i = (h64(x) * 0xD6E8FEB86659FD93ULL) >> 17 & (tsize - 1);
  for (;;) { if (tab[i].key == 0) { tab[i].key = x; tab[i].mx = mx; tab[i].dist = dist; tab[i].cid = cid; tcount++; return; }
    if (tab[i].key == x) return; i = (i + 1) & (tsize - 1); } }

/* cycles: id -> min, len, max; a separate uncapped hash from minimum to id */
static u128 *cmin_a, *cmax_a; static uint64_t *clen_a; static uint32_t ncyc, ccap;
static u128 *mkey; static uint32_t *mval; static uint64_t msize;
static uint64_t mslot(u128 x) { return (h64(x) * 0xA24BAED4963EE407ULL) >> 13 & (msize - 1); }
static void minsert(u128 x, uint32_t v) { uint64_t i = mslot(x); while (mkey[i]) i = (i + 1) & (msize - 1); mkey[i] = x; mval[i] = v; }
static uint32_t cycle_id(u128 mn, uint64_t len, u128 mx, int *isnew) {
  uint64_t i = mslot(mn);
  while (mkey[i]) { if (mkey[i] == mn) { *isnew = 0; return mval[i]; } i = (i + 1) & (msize - 1); }
  *isnew = 1;
  if (ncyc == ccap) { ccap = ccap ? 2 * ccap : 1024; cmin_a = realloc(cmin_a, ccap * sizeof(u128)); cmax_a = realloc(cmax_a, ccap * sizeof(u128)); clen_a = realloc(clen_a, ccap * sizeof(uint64_t)); }
  cmin_a[ncyc] = mn; cmax_a[ncyc] = mx; clen_a[ncyc] = len;
  if (2 * (uint64_t)(ncyc + 1) > msize) { u128 *ok = mkey; uint32_t *ov = mval; msize *= 2; mkey = calloc(msize, sizeof(u128)); mval = calloc(msize, 4);
    for (uint32_t c = 0; c < ncyc; c++) minsert(cmin_a[c], c); free(ok); free(ov); }
  minsert(mn, ncyc); return ncyc++;
}

/* insert the tail DPs of x0 (first mu points x0..x_{mu-1}); tailmx_after = max over cycle (and beyond) */
static u128 *dpv; static uint64_t *dpi; static u128 *segmx; static uint64_t dpcap;
static void insert_tail(u128 x0, uint64_t nwalk, uint64_t mu, u128 restmx, uint32_t cid) {
  /* walk x0..x_{nwalk-1}; a DP at index i gets dist = mu - i */
  uint64_t n = 0; u128 x = x0, run = 0; /* run = max since last DP (inclusive of the DP itself) */
  for (uint64_t i = 0; i < nwalk; i++) {
    if (isdp(x)) {
      if (n == dpcap) { dpcap = dpcap ? 2 * dpcap : 4096; dpv = realloc(dpv, dpcap * sizeof(u128)); dpi = realloc(dpi, dpcap * 8); segmx = realloc(segmx, dpcap * sizeof(u128)); }
      if (n) segmx[n - 1] = run;
      dpv[n] = x; dpi[n] = i; n++; run = 0;
    }
    if (x > run) run = x;
    u128 y = 3 * x + D; x = y >> ctz128(y);
  }
  if (n) segmx[n - 1] = run;
  u128 suf = restmx;
  for (uint64_t t = n; t-- > 0;) { if (segmx[t] > suf) suf = segmx[t]; insert(dpv[t], suf, mu - dpi[t], cid); }
}

int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage: fate_dp d lo hi cap skip3 K [progress]\n"); return 2; }
  D = parse(argv[1]); u128 lo = parse(argv[2]), hi = parse(argv[3]); cap = (uint64_t)parse(argv[4]); int skip3 = atoi(argv[5]);
  K = atoi(argv[6]); DPT = K >= 64 ? 1 : (UINT64_MAX >> K); const char *prog = argc > 7 ? argv[7] : NULL;
  tsize = 1 << 20; tab = calloc(tsize, sizeof(Ent)); msize = 1 << 16; mkey = calloc(msize, sizeof(u128)); mval = calloc(msize, 4);
  long deadline = argc > 8 ? atol(argv[8]) : 0; long t0 = (long)time(NULL);
  if (argc > 9) MAXENT = (uint64_t)atoll(argv[9]);
  /* env P198_ONLY=<m>: print only starts whose cycle minimum is m (fully buffered, for long analogue scans) */
  const char *only_s = getenv("P198_ONLY"); u128 only = only_s ? parse(only_s) : 0;
  if (only) setvbuf(stdout, NULL, _IOFBF, 1 << 16); else setvbuf(stdout, NULL, _IOLBF, 0);
  for (u128 x0 = lo | 1; x0 <= hi; x0 += 2) {
    if (gcd(x0, D) != 1 || (skip3 && x0 % 3 == 0)) continue;
    if (deadline && (long)time(NULL) - t0 >= deadline) { fprintf(stderr, "deadline reached before start "); put(x0, stderr); fputc('\n', stderr); break; }
    steps = 0; bad = 0;
    u128 maxexc = x0, x = x0, tort = x0; uint64_t j = 0, power = 1, lam = 0; Ent *e = NULL; int found = 0;
    uint64_t mu = 0, clen = 0; u128 cmn = 0; uint32_t cid = 0; const char *how = "hit";
    for (;;) {
      e = lookup(x);
      if (e) break;
      x = f(x); j++; if (bad) break;
      if (x > maxexc) maxexc = x;
      lam++;
      if (x == tort) { found = 1; break; }
      if (power == lam) { tort = x; power *= 2; lam = 0; }
    }
    if (!bad && e) {
      mu = j + e->dist; if (e->mx > maxexc) maxexc = e->mx; cid = e->cid; cmn = cmin_a[cid]; clen = clen_a[cid];
      insert_tail(x0, j, mu, e->mx, cid);
    } else if (!bad && found) {
      how = "brent";
      u128 t = x0, h = x0;
      for (uint64_t i = 0; i < lam; i++) h = f(h);
      while (!bad && t != h) { t = f(t); h = f(h); mu++; }
      u128 mn = t, mx = t, y = t;
      for (uint64_t i = 1; i < lam && !bad; i++) { y = f(y); if (y < mn) mn = y; if (y > mx) mx = y; }
      if (!bad) {
        int isnew; cid = cycle_id(mn, lam, mx, &isnew); cmn = mn; clen = lam;
        if (!isnew) {}
        else if (lam <= CYCSTORE) { y = t; for (uint64_t i = 0; i < lam; i++) { insert(y, mx, 0, cid); u128 z = 3 * y + D; y = z >> ctz128(z); } }
        else { y = t; for (uint64_t i = 0; i < lam; i++) { if (isdp(y)) insert(y, mx, 0, cid); u128 z = 3 * y + D; y = z >> ctz128(z); } }
        insert_tail(x0, mu, mu, mx, cid);
      }
    }
    if (only && (bad || cmn != only)) goto progress;
    put(x0, stdout);
    if (bad) { printf(" %s - - - ", bad == 1 ? "overflow" : "cap"); put(maxexc, stdout); printf(" %llu -\n", (unsigned long long)steps); }
    else { printf(" ok "); put(cmn, stdout); printf(" %llu %llu ", (unsigned long long)clen, (unsigned long long)mu);
      put(maxexc, stdout); printf(" %llu %s\n", (unsigned long long)steps, how); }
    if (only) fflush(stdout);
  progress:;
    static uint64_t nst = 0;
    if (prog && (++nst & 1023) == 1) { FILE *p = fopen(prog, "w"); if (p) { fprintf(p, "%ld last ", (long)time(NULL)); put(x0, p); fprintf(p, " table %llu cycles %u\n", (unsigned long long)tcount, ncyc); fclose(p); } }
  }
  return 0;
}
