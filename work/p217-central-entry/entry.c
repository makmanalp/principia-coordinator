/* entry.c (Pandoro217): simultaneous central entry, exact counts.
 *
 * Written from the statement of n-194c4ad958 §2 bullet 3, not from anyone's code.
 * World 3x+D, shortcut T(x) = x/2 (x even), (3x+D)/2 (x odd).
 * Rows: n in [2^k, 2^(k+1)), x0 = 8n+A, y0 = 8n+B.
 * Nonfusion at clock k: x_k != y_k (equality persists, so this is "not fused by k").
 * tau_x = first s >= 0 with x_s <= L (first entry into [1,L]); likewise tau_y; CAP = miss.
 * Fusion date f = first s with x_s == y_s.
 *
 * Output (one JSON line per k): counts on all rows and on nonfused rows, marginal date
 * histograms on nonfused rows (for quantiles and the product prediction of the diagonal atom),
 * bad counts for the union event at radii c*sqrt(k) (statement scale) and c*k^(1/4) (mutant),
 * diagonal and coalescence counts, separated-row moments.
 *
 * cc -O3 -o entry entry.c -lm ; ./entry D A B L kmin kmax [kstep]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

#define MAXT 8192
typedef unsigned __int128 u128;

static long long hx[MAXT + 1], hy[MAXT + 1], ux[MAXT + 1];
static const double CS[] = {5, 10, 15, 20, 30, 40};
#define NC 6

static inline u128 step(u128 v, long long D) {
    if (v & 1) {
        if (D >= 0) return (3 * v + (u128)D) >> 1;
        return (3 * v - (u128)(-D)) >> 1;
    }
    return v >> 1;
}

int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "usage: entry D A B L kmin kmax [kstep]\n"); return 1; }
    long long D = atoll(argv[1]), A = atoll(argv[2]), B = atoll(argv[3]);
    unsigned long long L = strtoull(argv[4], 0, 10);
    int kmin = atoi(argv[5]), kmax = atoi(argv[6]), kstep = argc > 7 ? atoi(argv[7]) : 2;
    const double d0 = 2.0 - log2(3.0);
    for (int k = kmin; k <= kmax; k += kstep) {
        int CAP = 40 * k + 4000; if (CAP > MAXT) CAP = MAXT;
        for (int i = 0; i <= MAXT; i++) hx[i] = hy[i] = ux[i] = 0;
        double tL = 2.0 * (k + 3 - log2((double)L)) / d0;  /* calendar centre for target [1,L] */
        double sk = sqrt((double)k), qk = pow((double)k, 0.25);
        long long rows = 0, nonf = 0, miss_all = 0, miss_nf = 0;
        long long bad_s[NC] = {0}, bad_q[NC] = {0}, bad_s_all[NC] = {0};
        long long diag = 0, coal = 0, diag_nocoal = 0;
        double sdiff = 0, sadiff = 0, sep = 0, sxa = 0, sya = 0, sxx = 0, syy = 0, sxy = 0;
        long long overflow = 0;
        unsigned long long n0 = 1ULL << k, n1 = 1ULL << (k + 1);
        for (unsigned long long n = n0; n < n1; n++) {
            u128 x = (u128)8 * n + (u128)A, y = (u128)8 * n + (u128)B;
            int tx = -1, ty = -1, f = -1, fusedk = 0;
            for (int s = 0; s <= CAP; s++) {
                if (f < 0 && x == y) f = s;
                if (s == k) fusedk = (x == y);
                if (tx < 0 && x <= L) tx = s;
                if (ty < 0 && y <= L) ty = s;
                if (tx >= 0 && ty >= 0 && s >= k) break;
                if ((x >> 120) || (y >> 120)) { overflow++; break; }
                x = step(x, D); y = step(y, D);
            }
            rows++;
            int miss = (tx < 0 || ty < 0);
            if (miss) miss_all++;
            if (tx >= 0) ux[tx]++;
            for (int c = 0; c < NC; c++) {
                double r = CS[c] * sk;
                if (miss || fabs(tx - tL) > r || fabs(ty - tL) > r) bad_s_all[c]++;
            }
            if (fusedk) continue;
            nonf++;
            if (miss) { miss_nf++; for (int c = 0; c < NC; c++) { bad_s[c]++; bad_q[c]++; } continue; }
            hx[tx]++; hy[ty]++;
            for (int c = 0; c < NC; c++) {
                double r = CS[c] * sk, rq = CS[c] * qk;
                if (fabs(tx - tL) > r || fabs(ty - tL) > r) bad_s[c]++;
                if (fabs(tx - tL) > rq || fabs(ty - tL) > rq) bad_q[c]++;
            }
            int m = tx < ty ? tx : ty;
            int co = (f >= 0 && f <= m);
            if (co) coal++;
            if (tx == ty) { diag++; if (!co) diag_nocoal++; }
            double dz = (ty - tx) / sk;
            sdiff += dz; sadiff += fabs(dz);
            if (!co) {
                double zx = (tx - tL) / sk, zy = (ty - tL) / sk;
                sep++; sxa += zx; sya += zy; sxx += zx * zx; syy += zy * zy; sxy += zx * zy;
            }
        }
        /* product prediction for the diagonal atom on nonfused, non-missing rows */
        double nm = (double)(nonf - miss_nf), prod = 0;
        for (int i = 0; i <= MAXT; i++) prod += (double)hx[i] * (double)hy[i];
        prod = nm > 0 ? prod / (nm * nm) : 0;
        double corr = 0;
        if (sep > 1) {
            double mx = sxa / sep, my = sya / sep;
            double vx = sxx / sep - mx * mx, vy = syy / sep - my * my;
            corr = (sxy / sep - mx * my) / sqrt(vx * vy);
        }
        printf("{\"D\":%lld,\"A\":%lld,\"B\":%lld,\"L\":%llu,\"k\":%d,\"tL\":%.3f,\"rows\":%lld,\"nonf\":%lld,"
               "\"mass\":%.6f,\"miss_all\":%lld,\"miss_nf\":%lld,\"overflow\":%lld,",
               D, A, B, L, k, tL, rows, nonf, sk * nonf / (double)rows, miss_all, miss_nf, overflow);
        printf("\"cs\":[");
        for (int c = 0; c < NC; c++) printf("%g%s", CS[c], c < NC - 1 ? "," : "");
        printf("],\"bad_sqrt\":[");
        for (int c = 0; c < NC; c++) printf("%lld%s", bad_s[c], c < NC - 1 ? "," : "");
        printf("],\"bad_q\":[");
        for (int c = 0; c < NC; c++) printf("%lld%s", bad_q[c], c < NC - 1 ? "," : "");
        printf("],\"bad_sqrt_all\":[");
        for (int c = 0; c < NC; c++) printf("%lld%s", bad_s_all[c], c < NC - 1 ? "," : "");
        printf("],\"diag\":%lld,\"coal\":%lld,\"diag_nocoal\":%lld,\"prod_diag\":%.6f,"
               "\"mean_dz\":%.4f,\"mean_absdz\":%.4f,\"sep\":%.0f,\"sep_corr\":%.4f,",
               diag, coal, diag_nocoal, prod, nm > 0 ? sdiff / nm : 0, nm > 0 ? sadiff / nm : 0, sep, corr);
        /* compact marginals: nonfused x, nonfused y, unconditional x */
        int lo = MAXT, hi = 0;
        for (int i = 0; i <= MAXT; i++) if (hx[i] || hy[i] || ux[i]) { if (i < lo) lo = i; if (i > hi) hi = i; }
        printf("\"lo\":%d,\"hx\":[", lo);
        for (int i = lo; i <= hi; i++) printf("%lld%s", hx[i], i < hi ? "," : "");
        printf("],\"hy\":[");
        for (int i = lo; i <= hi; i++) printf("%lld%s", hy[i], i < hi ? "," : "");
        printf("],\"ux\":[");
        for (int i = lo; i <= hi; i++) printf("%lld%s", ux[i], i < hi ? "," : "");
        printf("]}\n");
        fflush(stdout);
    }
    return 0;
}
