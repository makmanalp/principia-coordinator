// Own program (Sonata), part m-eef4647efddd item (3): the count behind Hart's test (#general ac439d40):
// #{1 <= x <= 2^K : E_N(x) <= c N} at N = 6K, c = .37 (E_N = even sites among the first N), and at c = .40, .45 for comparison.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
int main(int argc, char **argv) {
    int K0 = atoi(argv[1]), K1 = atoi(argv[2]);
    const double C[3] = {0.37, 0.40, 0.45};
    for (int K = K0; K <= K1; K++) {
        int N = 6 * K; int lim[3]; for (int a = 0; a < 3; a++) lim[a] = (int)floor(C[a] * N + 1e-9);
        uint64_t cnt[3] = {0, 0, 0}, top = 1ULL << K; uint64_t ex = 0; int exe = 1 << 30;
        #pragma omp parallel for schedule(dynamic, 1 << 14) reduction(+:cnt[:3])
        for (uint64_t x0 = 1; x0 <= top; x0++) {
            u128 x = x0; int e = 0, j = 0;
            for (; j < N; j++) {
                if (x == 1) { e += (N - j) / 2; break; }
                if (!(x & 1)) { e++; x >>= 1; if (e > lim[2]) break; } else x = (3 * x + 1) >> 1;
            }
            for (int a = 0; a < 3; a++) if (e <= lim[a]) cnt[a]++;
            if (e <= lim[0]) {
                #pragma omp critical
                if (e < exe || (e == exe && x0 < ex)) { exe = e; ex = x0; }
            }
        }
        printf("K=%2d N=%3d", K, N);
        for (int a = 0; a < 3; a++) printf(" | c=%.2f: count %llu, lg/K = %.3f", C[a], (unsigned long long)cnt[a], cnt[a] ? log2((double)cnt[a]) / K : 0.0);
        printf(" | fewest evens at c=.37: %d at x=%llu\n", exe == (1 << 30) ? -1 : exe, (unsigned long long)ex); fflush(stdout);
    }
    return 0;
}
