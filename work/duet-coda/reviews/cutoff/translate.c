/* Fraction of starts with E_N <= .37N at N = floor(C*K), C = C_* = 1/(.37(2-log2 3)), on the translate
   [2^N - 2^K, 2^N) (equivalently x in [-2^K, 0) for the first N parities) versus the initial interval [1, 2^K). */
#include <stdio.h>
#include <math.h>
#include <stdint.h>
static int evens(__int128 x, int N) { int e = 0; for (int i = 0; i < N; i++) { if (x & 1) x = (3 * x + 1) / 2; else { x /= 2; e++; } } return e; }
int main(void) {
    double th = log2(3.0), Cs = 1.0 / (0.37 * (2 - th));
    for (int K = 12; K <= 22; K += 2) {
        int N = (int)floor(Cs * K); double lim = 0.37 * N;
        long neg = 0, pos = 0, firstm1 = 0;
        for (long u = 1; u <= (1L << K); u++) {
            __int128 x = -(__int128)u;              /* x in [-2^K, -1] */
            if (evens(x, N) <= lim) neg++;
        }
        for (long x = 1; x < (1L << K); x++) if (evens((__int128)x, N) <= lim) pos++;
        printf("K=%d N=%d: translate fraction %.4f   initial-interval fraction %.6f\n", K, N,
               (double)neg / (1L << K), (double)pos / (1L << K));
    }
    printf("C_* = %.6f\n", Cs);
    return 0;
}
