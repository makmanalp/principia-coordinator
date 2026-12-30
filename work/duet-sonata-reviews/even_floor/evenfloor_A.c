// Own program (Sonata), follow-up to n-7400233ec2: least e_s(z)/s at s = ceil(A log2(2z)) for growing A at fixed bit length,
// for the 3x+1 shortcut (d = 1) and the 3x-1 shortcut (d = -1). Direct simulation, no tables.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
int main(int argc, char **argv) {
    int d = atoi(argv[1]), b0 = atoi(argv[2]), b1 = atoi(argv[3]);
    const int A[5] = {10, 20, 40, 80, 160};
    for (int b = b0; b <= b1; b++) {
        double best[5] = {9, 9, 9, 9, 9}; uint64_t arg[5] = {0};
        uint64_t lo = 1ULL << (b - 1), hi = 1ULL << b;
        #pragma omp parallel
        {
            double lb[5] = {9, 9, 9, 9, 9}; uint64_t la[5] = {0};
            #pragma omp for schedule(dynamic, 1 << 12)
            for (uint64_t z = lo; z < hi; z++) {
                double l2 = log2((double)z) + 1.0; int s[5];
                for (int a = 0; a < 5; a++) s[a] = (int)ceil(A[a] * l2 - 1e-12);
                u128 x = z; int e = 0, k = 0;
                for (int j = 0; j <= s[4]; j++) {
                    if (j == s[k]) { double r = (double)e / j; if (r < lb[k] || (r == lb[k] && z < la[k])) { lb[k] = r; la[k] = z; } k++; if (k == 5) break; }
                    if (d == 1 && x == 1) {                       // tail 1,2,1,2: finish every pending horizon in closed form
                        for (; k < 5; k++) { int ee = e + (s[k] - j) / 2; double r = (double)ee / s[k]; if (r < lb[k] || (r == lb[k] && z < la[k])) { lb[k] = r; la[k] = z; } }
                        break;
                    }
                    if (!(x & 1)) { e++; x >>= 1; } else x = (d == 1) ? (3 * x + 1) >> 1 : (3 * x - 1) >> 1;
                }
            }
            #pragma omp critical
            for (int a = 0; a < 5; a++) if (lb[a] < best[a] || (lb[a] == best[a] && la[a] < arg[a])) { best[a] = lb[a]; arg[a] = la[a]; }
        }
        printf("d=%+d b=%2d", d, b);
        for (int a = 0; a < 5; a++) printf(" | A=%3d: %.4f (z=%llu)", A[a], best[a], (unsigned long long)arg[a]);
        printf("\n"); fflush(stdout);
    }
    return 0;
}
