// Own replay (Sonata) for DreamingOfClouds's CrestComplementMergers: first-merge clocks of the post-crest pair
// (3^d (Y+1) - 1, Y), Y = K/3^d - 1 (mod 2^U), over the complementary half K = 3 (mod 4).  T = shortcut map.
// A class Y mod 2^u merges at clock u iff T^u X = T^u Y and (#odd steps of X) + d = (#odd steps of Y)  [equal slopes].
// Output: per d, the number of first-merge classes at each clock; coverage of the half by clock u for D = {1,3,5} and for all odd d <= DMAX;
// and (U = 20 only) a byte per K with the mask of d in {1,3,5} that merge by clock 20.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc, char **argv) {
    int U = atoi(argv[1]), DMAX = atoi(argv[2]);
    int nd = (DMAX + 1) / 2;
    uint64_t mod = 1ULL << U, N = mod >> 2;
    uint64_t inv3 = 1; for (int i = 0; i < 6; i++) inv3 *= 2 - 3 * inv3;          // 3^-1 mod 2^64
    static uint64_t first[16][64]; static uint64_t cov135[64], covall[64];
    unsigned char *mask = (U == 20) ? calloc(mod, 1) : NULL;
    #pragma omp parallel
    {
        uint64_t f[16][64] = {{0}}, c135[64] = {0}, call[64] = {0};
        #pragma omp for schedule(static)
        for (uint64_t i = 0; i < N; i++) {
            uint64_t K = 4 * i + 3; int best135 = 99, bestall = 99; uint64_t p3 = 1, ip = 1;
            for (int di = 0; di < nd; di++) {
                int d = 2 * di + 1;
                if (di == 0) { p3 = 3; ip = inv3; } else { p3 *= 9; ip *= inv3 * inv3; }
                uint64_t Y = ((K * ip) & (mod - 1)) - 1;          // K/3^d is odd, so Y >= 0
                u128 X = (u128)p3 * (Y + 1) - 1; u128 y = Y; int ox = 0, oy = 0, fm = 99;
                for (int u = 1; u <= U; u++) {
                    if (X & 1) { X = (3 * X + 1) >> 1; ox++; } else X >>= 1;
                    if (y & 1) { y = (3 * y + 1) >> 1; oy++; } else y >>= 1;
                    if (X == y && ox + d == oy) { fm = u; break; }
                }
                if (fm <= U) { f[di][fm]++; if (fm < bestall) bestall = fm; if (d <= 5 && fm < best135) best135 = fm;
                               if (mask && d <= 5) mask[K] |= (1 << di); }
            }
            if (best135 <= U) c135[best135]++;
            if (bestall <= U) call[bestall]++;
        }
        #pragma omp critical
        { for (int a = 0; a < 16; a++) for (int b = 0; b < 64; b++) first[a][b] += f[a][b];
          for (int b = 0; b < 64; b++) { cov135[b] += c135[b]; covall[b] += call[b]; } }
    }
    for (int di = 0; di < nd; di++) { printf("d=%d first-merge classes by clock:", 2 * di + 1);
        for (int u = 1; u <= U; u++) if (first[di][u]) printf(" %d:%llu", u, (unsigned long long)(first[di][u] >> (U - u)));
        printf("\n"); }
    uint64_t a = 0, b = 0;
    for (int u = 1; u <= U; u++) { a += cov135[u]; b += covall[u];
        if (u >= 8 && (u % 2 == 0 || u == U)) printf("clock <= %d: coverage of the half, d in {1,3,5}: %.6f ; all odd d <= %d: %.6f\n", u, (double)a / N, DMAX, (double)b / N); }
    if (mask) { FILE *fp = fopen("mask20.bin", "wb"); fwrite(mask, 1, mod, fp); fclose(fp); }
    return 0;
}
