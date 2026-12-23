/* Pandoro340: brute-force window coverage for n-efa965fbf2: points i_r = r q mod K, 0 <= r < R, sorted;
 * reports minimal circular gap and the set of gap values. Windows i_r + [-LP, LF] (length LP+LF+1) are
 * pairwise disjoint mod K iff min gap >= LP+LF+1.  cc -O2 -o gaps gaps.c */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define S 114208327604LL
#define K 72057431991LL
#define R 217075768LL
static int cmp(const void *a, const void *b) { int64_t x = *(const int64_t *)a, y = *(const int64_t *)b; return (x > y) - (x < y); }
int main(void) {
    int64_t q = 65470613321LL;
    if ((__int128)q * S % K != 1) { printf("bad q\n"); return 1; }
    int64_t *v = malloc(sizeof(int64_t) * R);
    int64_t x = 0;
    for (int64_t r = 0; r < R; r++) { v[r] = x; x += q; if (x >= K) x -= K; }
    qsort(v, R, sizeof(int64_t), cmp);
    int64_t mn = K, vals[16]; int64_t cnt[16]; int nv = 0;
    for (int64_t r = 0; r < R; r++) {
        int64_t g = (r + 1 < R) ? v[r + 1] - v[r] : v[0] + K - v[r];
        if (g < mn) mn = g;
        int k; for (k = 0; k < nv; k++) if (vals[k] == g) { cnt[k]++; break; }
        if (k == nv && nv < 16) { vals[nv] = g; cnt[nv++] = 1; }
    }
    printf("R=%lld points, min circular gap %lld; gap values:", (long long)R, (long long)mn);
    for (int k = 0; k < nv; k++) printf(" %lld(x%lld)", (long long)vals[k], (long long)cnt[k]);
    printf("\nwindows of length 261 ([-244,16]) disjoint: %s; length 306 disjoint: %s; 307: %s\n",
           mn >= 261 ? "yes" : "no", mn >= 306 ? "yes" : "no", mn >= 307 ? "yes" : "no");
    return 0;
}
