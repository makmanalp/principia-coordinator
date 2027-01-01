// Own replay (Sonata) for part m-2eb19fd508cb: @anton's n-3e20a8497e, cheaper visitors to Y = T^(3l) m on an H^l opening.
// T = shortcut map, N(x) = -T(-x) (x/2 or (3x-1)/2).  m + 5 = 8^l u, Y = 9^l u - 5.
// For every w < 2^22 and every clock s <= CAP: if T^s w = Y(m) for some m with w < m < 2^22 (a "cheaper visit"), check
//  (A) the number j of odd departures of w before that clock exceeds 2l                      [item 2: j <= 2l would force w >= m]
//  (B) stripping the last 2l odd departures: q = clock of the (2l)-th last odd departure, e = s - q - 3l >= 0, z = T^q w,
//      d = 2^e (m+5) - z is odd, 5 <= d <= 5*2^e, and N^(3l+e) d = 5 with exactly 2l odd departures   [item 1: Z_(e,d) is visited]
//  (C) if m = 1 mod 3^r (r maximal, r >= 1) then j > 2l + r                                  [item 3]
// Also: the price inequality 8^[d odd] p(d) <= 4 p(N d) whenever N d >= 5 (p(d) = d^2, p(7) = 50), d < 2*10^6  [item 2],
// and a bitmap of the m that have at least one cheaper visitor to some Y_l, l <= 3 (for item 4).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define LIM (1u << 22)
#define CAP 160
int main(void) {
    unsigned long long bad_price = 0;
    for (unsigned long long d = 1; d < 2000000; d++) {
        unsigned long long nd = (d & 1) ? (3 * d - 1) / 2 : d / 2;
        if (nd < 5) continue;
        u128 pd = (d == 7) ? 50 : (u128)d * d, pn = (nd == 7) ? 50 : (u128)nd * nd;
        if (d < 5 || ((d & 1) ? 8 : 1) * pd > 4 * pn) bad_price++;
    }
    printf("price inequality, d < 2000000 with N d >= 5: violations %llu\n", bad_price);
    unsigned char *has = calloc(LIM, 1);
    for (int l = 1; l <= 3; l++) {
        uint64_t p9 = 1, p8 = 1; for (int i = 0; i < l; i++) { p9 *= 9; p8 *= 8; }
        unsigned long long hits = 0, badA = 0, badB = 0, badC = 0, withr = 0, early = 0; int maxe = 0, minj_excess = 999, minC = 999;
        uint64_t ex[4] = {0, 0, 0, 0};
        #pragma omp parallel for schedule(dynamic, 4096) reduction(+:hits,badA,badB,badC,withr,early) reduction(max:maxe) reduction(min:minj_excess,minC)
        for (uint32_t w = 1; w < LIM; w++) {
            u128 orb[CAP + 1]; int oddc[CAP + 1]; int oddpos[CAP + 1]; int no = 0;
            orb[0] = w; oddc[0] = 0;
            for (int s = 1; s <= CAP; s++) {
                u128 x = orb[s - 1];
                if (x & 1) { oddpos[no++] = s - 1; orb[s] = (3 * x + 1) >> 1; } else orb[s] = x >> 1;
                oddc[s] = no;
                u128 v = orb[s];
                if ((v + 5) % p9) continue;
                u128 u = (v + 5) / p9; if (u == 0) continue;
                u128 m128 = p8 * u - 5; if (m128 >= LIM || m128 <= w) continue;
                uint32_t m = (uint32_t)m128; int j = no;
                hits++; has[m] = 1;
                if (j <= 2 * l) { badA++; }
                if (j - 2 * l < minj_excess) minj_excess = j - 2 * l;
                if (s < 3 * l) early++;
                int okB = 0;
                if (j >= 2 * l) {
                    int q = oddpos[no - 2 * l]; int e = s - q - 3 * l;
                    if (e >= 0 && e < 100) {
                        u128 z = orb[q], top = ((u128)(m + 5)) << e;
                        if (top > z) {
                            u128 d = top - z;
                            if ((d & 1) && d >= 5 && d <= ((u128)5 << e)) {
                                int od = 0; u128 y = d;
                                for (int i = 0; i < 3 * l + e; i++) { if (y & 1) { y = (3 * y - 1) >> 1; od++; } else y >>= 1; }
                                if (y == 5 && od == 2 * l) { okB = 1; if (e > maxe) maxe = e; }
                            }
                        }
                    }
                }
                if (!okB) { badB++; if (!ex[0]) { ex[0] = w; ex[1] = m; ex[2] = s; ex[3] = j; } }
                if (m % 3 == 1) {
                    int r = 0; uint32_t t = m - 1; while (t && t % 3 == 0) { t /= 3; r++; }
                    withr++;
                    if (j <= 2 * l + r) badC++;
                    if (j - 2 * l - r < minC) minC = j - 2 * l - r;
                }
            }
        }
        printf("l = %d: cheaper visits (w < m < 2^22, clock <= %d): %llu ; with j <= 2l: %llu (least j - 2l = %d) ; at a clock below 3l: %llu ; decomposition failures: %llu (largest e seen %d) ; visits with m = 1 mod 3: %llu, of which j <= 2l + r: %llu (least j - 2l - r = %d)\n",
               l, CAP, hits, badA, minj_excess, early, badB, maxe, withr, badC, minC);
        if (badB) printf("   first decomposition failure: w = %llu, m = %llu, clock %llu, j = %llu\n", (unsigned long long)ex[0], (unsigned long long)ex[1], (unsigned long long)ex[2], (unsigned long long)ex[3]);
    }
    FILE *fp = fopen("has.bin", "wb"); fwrite(has, 1, LIM, fp); fclose(fp);
    return 0;
}
