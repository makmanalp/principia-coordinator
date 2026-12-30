// Own program (Sonata) for part m-eef4647efddd, item (1).
// Shortcut map T(x) = x/2 (x even), (3x+1)/2 (x odd). e_s(z) = number of even sites among z, Tz, ..., T^(s-1) z.
// For every z in [1, 2^N): s_A = ceil(A * log2(2z)) for A in {5, 10, 20}; record, per bit length, the least e_s/s and its start.
// Speed-up: a table for y < 2^TB of (steps to reach 1, even sites on the way); from 1 the orbit is 1,2,1,2,...
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <omp.h>
#define TB 22
typedef unsigned __int128 u128;
static uint16_t *t1, *ev1;
static inline int evens_from(uint64_t y, int r) {            // even sites among the next r sites starting at y (y < 2^TB)
    if (r <= 0) return 0;
    if (r >= t1[y]) return ev1[y] + (r - t1[y]) / 2;          // then 1,2,1,2: even sites at odd offsets
    int e = 0; u128 x = y;
    for (int i = 0; i < r; i++) { if (!(x & 1)) { e++; x >>= 1; } else x = (3 * x + 1) >> 1; }
    return e;
}
int main(int argc, char **argv) {
    int N = argc > 1 ? atoi(argv[1]) : 28;
    const int A[3] = {5, 10, 20};
    uint64_t TS = 1ULL << TB;
    t1 = malloc(TS * sizeof(uint16_t)); ev1 = malloc(TS * sizeof(uint16_t));
    t1[1] = 0; ev1[1] = 0; t1[0] = 0; ev1[0] = 0;
    for (uint64_t y = 2; y < TS; y++) {                         // direct, no recursion needed for correctness
        u128 x = y; int t = 0, e = 0;
        while (x != 1 && (x >= y)) { if (!(x & 1)) { e++; x >>= 1; } else x = (3 * x + 1) >> 1; t++; }
        if (x != 1) { t += t1[(uint64_t)x]; e += ev1[(uint64_t)x]; }
        t1[y] = t; ev1[y] = e;
    }
    double best[3][65]; uint64_t arg[3][65]; int be[3][65], bs[3][65];
    for (int a = 0; a < 3; a++) for (int b = 0; b < 65; b++) { best[a][b] = 9; arg[a][b] = 0; }
    for (int b = 3; b <= N; b++) {
        uint64_t lo = 1ULL << (b - 1), hi = 1ULL << b;
        #pragma omp parallel
        {
            double lb[3] = {9, 9, 9}; uint64_t la[3] = {0, 0, 0}; int le[3], ls[3];
            #pragma omp for schedule(dynamic, 1 << 16)
            for (uint64_t z = lo; z < hi; z++) {
                double l2 = log2((double)z) + 1.0; int s[3], done[3] = {0, 0, 0}, ee[3];
                for (int a = 0; a < 3; a++) s[a] = (int)ceil(A[a] * l2 - 1e-12);
                u128 x = z; int j = 0, e = 0;
                while (x >= TS) {
                    for (int a = 0; a < 3; a++) if (!done[a] && s[a] == j) { ee[a] = e; done[a] = 1; }
                    if (j >= s[2]) break;
                    if (!(x & 1)) { e++; x >>= 1; } else x = (3 * x + 1) >> 1;
                    j++;
                }
                for (int a = 0; a < 3; a++) if (!done[a]) ee[a] = e + evens_from((uint64_t)x, s[a] - j);
                for (int a = 0; a < 3; a++) { double r = (double)ee[a] / s[a]; if (r < lb[a] || (r == lb[a] && z < la[a])) { lb[a] = r; la[a] = z; le[a] = ee[a]; ls[a] = s[a]; } }
            }
            #pragma omp critical
            for (int a = 0; a < 3; a++) if (lb[a] < best[a][b] || (lb[a] == best[a][b] && la[a] < arg[a][b])) { best[a][b] = lb[a]; arg[a][b] = la[a]; be[a][b] = le[a]; bs[a][b] = ls[a]; }
        }
        printf("b=%2d", b);
        for (int a = 0; a < 3; a++) printf(" | A=%2d min %.4f = %d/%d at z=%llu", A[a], best[a][b], be[a][b], bs[a][b], (unsigned long long)arg[a][b]);
        printf("\n"); fflush(stdout);
    }
    return 0;
}
