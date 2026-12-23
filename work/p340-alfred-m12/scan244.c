/* Pandoro340 (from Pandoro328's scan.c): depth LP (default 244), logs every value reaching depth >= REC (default 235) with its depth.
 * Pandoro328: independent exhaustive scan for alfredrossi part 14 (n-efa965fbf2).
 * Written from the statement (sections 2-3), not from the posted pseudocode.
 * Window J=[-LP,LF]; clock b_j = a_{j+1}-a_j, a_j = floor(j S/K).
 * back step: given D_{j+1}, u = 2^{b_j} D_{j+1}; D_j = round(u/3); eta_j = u - 3 D_j in {-1,0,1}.
 * Two-level constraint: if b_j == 1 then eta_j * eta_{j+1} != -1.
 * Future test: D_0 mod 2^{a_LF} must lie in F = { back(n, 0, LF) mod 2^{a_LF} : 0 <= n < 3^LF }.
 * Past test: back(d, -LP, 0) must not fail.
 * Usage: scan LO HI NTHREADS   (scans LO <= d < HI), prints depth histogram and full survivors.
 * cc -O2 -o scan scan.c -lpthread
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

#define S 114208327604LL
#define K 72057431991LL
#ifndef LP
#define LP 244
#endif
#ifndef REC
#define REC 235
#endif
#define LF 16

static int bclk[LP + LF];            /* bclk[j+LP] = b_j for j in [-LP, LF) */
static uint64_t *Fbits;              /* bitset of size 2^aF */
static int aF;
static int64_t LO, HI;
static int NT;
static uint64_t hist[LP + 2][64];    /* per thread depth histogram */
static int64_t surv[64][4096];
static int sdep[64][4096];
static int nsurv[64];

static int64_t floordiv(int64_t x, int64_t y) { int64_t q = x / y; if ((x % y) && ((x < 0) != (y < 0))) q--; return q; }
static int64_t aa(int64_t j) { return floordiv(j * S, K); }

/* backward from n = D_r down to D_l; returns number of completed steps; *out = D_l when complete */
static inline int back(int64_t n, int l, int r, int64_t *out) {
    int last = 0, steps = 0;
    for (int j = r - 1; j >= l; j--) {
        int b = bclk[j + LP];
        int64_t u = n << b;
        int64_t m = floordiv(u + 1, 3);
        int eta = (int)(u - 3 * m);
        if (b == 1 && eta * last == -1) { *out = n; return steps; }
        last = eta; n = m; steps++;
    }
    *out = n; return steps;
}

static void *worker(void *arg) {
    int t = (int)(intptr_t)arg;
    uint64_t mask = (1ULL << aF) - 1;
    for (int64_t d = LO + t; d < HI; d += NT) {
        uint64_t rr = (uint64_t)d & mask;
        if (!((Fbits[rr >> 6] >> (rr & 63)) & 1)) { hist[LP + 1][t]++; continue; }
        int64_t o;
        int s = back(d, -LP, 0, &o);
        hist[s][t]++;
        if (s >= REC && nsurv[t] < 4096) { sdep[t][nsurv[t]] = s; surv[t][nsurv[t]++] = d; }
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage\n"); return 1; }
    LO = atoll(argv[1]); HI = atoll(argv[2]); NT = atoi(argv[3]);
    if (NT > 64) NT = 64;
    for (int j = -LP; j < LF; j++) bclk[j + LP] = (int)(aa(j + 1) - aa(j));
    aF = (int)(aa(LF) - aa(0));
    Fbits = calloc((1ULL << aF) / 64, 8);
    int64_t M = 1; for (int i = 0; i < LF; i++) M *= 3;
    uint64_t mask = (1ULL << aF) - 1, nF = 0;
    for (int64_t n = 0; n < M; n++) {
        int64_t o; int s = back(n, 0, LF, &o);
        if (s < LF) continue;
        uint64_t rr = (uint64_t)o & mask;   /* two's complement & mask == mod 2^aF */
        if (!((Fbits[rr >> 6] >> (rr & 63)) & 1)) { Fbits[rr >> 6] |= 1ULL << (rr & 63); nF++; }
    }
    printf("aF %d  |F| %llu\n", aF, (unsigned long long)nF);
    pthread_t th[64];
    for (int t = 0; t < NT; t++) pthread_create(&th[t], NULL, worker, (void *)(intptr_t)t);
    for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
    printf("range [%lld, %lld)\n", (long long)LO, (long long)HI);
    uint64_t notF = 0; for (int t = 0; t < NT; t++) notF += hist[LP + 1][t];
    printf("fail future %llu\n", (unsigned long long)notF);
    /* cumulative: passing F and completing >= k past steps */
    uint64_t cum = 0;
    uint64_t tot[LP + 1];
    for (int s = 0; s <= LP; s++) { tot[s] = 0; for (int t = 0; t < NT; t++) tot[s] += hist[s][t]; }
    for (int s = LP; s >= 0; s--) {
        cum += tot[s];
        if (s == 0 || s == 1 || s == 13 || s == 23 || s == 105 || s == 200 || s == 235 || s >= 230 || (s % 25 == 0))
            printf("reach>=%d %llu\n", s, (unsigned long long)cum);
    }
    printf("reached>=REC=%d (value:steps completed, LP=%d):", REC, LP);
    for (int t = 0; t < NT; t++) for (int i = 0; i < nsurv[t]; i++) printf(" %lld:%d", (long long)surv[t][i], sdep[t][i]);
    printf("\n");
    return 0;
}
