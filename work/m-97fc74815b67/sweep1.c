/* World 1: rows 494 and 4778, every n < 3^14 (one terminal in each class of n mod 3^14).
   Checks that both arms b and 9b-1 reach 1 under the shortcut map. Exact 128-bit integers with an
   overflow guard. Own code (Dingus62); reference version: world1.py (Python, n <= 200). */
#include <stdio.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int reach(u128 n, long cap, long *steps, int *ovf) {
    long k = 0;
    const u128 LIM = ((u128)1) << 125;
    while (n != 1) {
        if (n & 1) { if (n >= LIM) { *ovf = 1; return 0; } n = (3 * n + 1) >> 1; }
        else n >>= 1;
        if (++k > cap) return 0;
    }
    *steps = k; return 1;
}
int main(void) {
    const uint64_t B0[2] = {329662941364306ULL, 577913705201746ULL};
    const uint64_t B1[2] = {1711891286065152ULL, 1444408272617472ULL};
    const int ROW[2] = {494, 4778};
    const long N = 4782969; /* 3^14 */
    for (int r = 0; r < 2; r++) {
        long bad = 0, maxs = 0, onslice = 0, v13 = 0; int ovf = 0; long argmax = -1;
        for (long n = 0; n < N; n++) {
            u128 b = (u128)B0[r] + (u128)B1[r] * (u128)n;
            if (b % 2359296 == 82) onslice++;
            u128 h = (b - 82) / 288;
            if ((h & 8191) == 0 && (h & 16383) != 0) v13++;
            long s1 = 0, s2 = 0;
            int ok = reach(b, 1000000, &s1, &ovf) && reach(9 * b - 1, 1000000, &s2, &ovf);
            if (!ok) { bad++; if (bad < 5) printf("row %d n=%ld NOT VERIFIED\n", ROW[r], n); }
            if (s1 > maxs) { maxs = s1; argmax = n; }
            if (s2 > maxs) { maxs = s2; argmax = n; }
        }
        printf("row %d: n < %ld tested %ld, on slice %ld, v2(h)=13 exactly %ld, not verified %ld, overflow %d, max steps %ld (n=%ld)\n",
               ROW[r], N, N, onslice, v13, bad, ovf, maxs, argmax);
    }
    return 0;
}
