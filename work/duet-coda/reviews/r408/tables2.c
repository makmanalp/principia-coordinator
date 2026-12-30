/* Coda's independent replay of n-4081108358 §4 (residue tables at Q = 3^18), written from the note's text.
   Values are c^h / 2^a with c = 3, stored as key = h<<7 | a and ordered by lg = h*log2(3) - a.
   V_1 = (1);  V_{j+1}(v) = insert 1 into coordinatewise max over legal d of 3*2^-d * V_j((2^d v - 1)/3),
   legal: 2^d v = 1 mod 3 and (2^d v - 1)/3 a unit mod 3.  Full tables through j = 16; V_17 and V_18 are
   streamed along the orbit v_n = 2^-n mod 3^18 (2 is a primitive root), using 2^d v_n = v_{n-d}. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef uint16_t key_t2;
static double LG[19 * 128];
#define H(k) ((k) >> 7)
#define A(k) ((k) & 127)
static int DSLACK = 5;           /* we try d <= 3j+1+DSLACK and record whether d > 3j+1 is ever needed */
static long need_big_d = 0;

static uint64_t P3[20];
static inline uint64_t uidx(uint64_t v) { return 2 * (v / 3) + (v % 3) - 1; }

/* combine: out[0..j-1] = coordinatewise max over candidate lists (each with h+1, a+d), then insert key 0 */
static inline void finish(key_t2 *best, int j, key_t2 *out) {
    int k = 0, ins = 0;
    for (int i = 0; i < j; i++) {
        if (!ins && LG[best[i]] < 0.0) { out[k++] = 0; ins = 1; }
        out[k++] = best[i];
    }
    if (!ins) out[k++] = 0;
}

int main(int argc, char **argv) {
    if (argc > 1) DSLACK = atoi(argv[1]);
    int TOP = argc > 2 ? atoi(argv[2]) : 18;
    const int J2 = TOP - 2, J1 = TOP - 1;
    const double L3 = log2(3.0);
    for (int h = 0; h < 19; h++) for (int a = 0; a < 128; a++) LG[h * 128 + a] = h * L3 - a;
    P3[0] = 1; for (int i = 1; i < 20; i++) P3[i] = 3 * P3[i - 1];

    /* ---- full tables j = 1..16 ---- */
    key_t2 *T = malloc(2 * sizeof(key_t2));      /* level 1: units 1,2 */
    T[0] = 0; T[1] = 0;
    int maxdistinct = 0, maxdistinct16 = 0; long bound_viol = 0;
    for (int j = 1; j < J2; j++) {               /* build level j+1 from level j */
        uint64_t M = P3[j + 1], Mj = P3[j];
        uint64_t nunits = 2 * P3[j];
        key_t2 *T2 = malloc(nunits * (j + 1) * sizeof(key_t2));
        if (!T2) { fprintf(stderr, "alloc fail level %d\n", j + 1); return 1; }
        int dmax = 3 * j + 1 + DSLACK;
        uint64_t pw[80]; pw[0] = 1; for (int d = 1; d <= dmax; d++) pw[d] = (pw[d - 1] * 2) % M;
        for (uint64_t v = 1; v < M; v++) {
            if (v % 3 == 0) continue;
            key_t2 best[20]; int bestd[20]; int any = 0;
            for (int d = 1; d <= dmax; d++) {
                uint64_t x = (pw[d] * v) % M;
                if (x % 3 != 1 || x % 9 == 1) continue;
                uint64_t u = (x - 1) / 3;            /* < 3^j */
                (void)Mj;
                key_t2 *src = T + uidx(u) * j;
                for (int k = 0; k < j; k++) {
                    key_t2 c = src[k] + 128 + d;
                    if (!any || LG[c] > LG[best[k]]) { best[k] = c; bestd[k] = d; }
                }
                any = 1;
            }
            if (!any) { fprintf(stderr, "no legal d at level %d v=%llu\n", j + 1, (unsigned long long)v); return 1; }
            for (int k = 0; k < j; k++) if (bestd[k] > 3 * j + 1) need_big_d++;
            finish(best, j, T2 + uidx(v) * (j + 1));
        }
        free(T);
        T = T2;
        int J = j + 1;
        /* stats: distinct keys per coordinate, and the bounds (c/16)^(J-1) <= threshold <= (c/2)^(J-1) */
        static unsigned char seen[20][19 * 128];
        memset(seen, 0, sizeof seen);
        double lo = (J - 1) * (L3 - 4) - 1e-9, hi = (J - 1) * (L3 - 1) + 1e-9;
        for (uint64_t i = 0; i < nunits; i++)
            for (int k = 0; k < J; k++) {
                key_t2 c = T[i * J + k];
                seen[k][c] = 1;
                if (LG[c] < lo || LG[c] > hi) bound_viol++;
            }
        for (int k = 0; k < J; k++) {
            int cnt = 0; for (int c = 0; c < 19 * 128; c++) cnt += seen[k][c];
            if (cnt > maxdistinct) maxdistinct = cnt;
            if (J == J2 && cnt > maxdistinct16) maxdistinct16 = cnt;
        }
        fprintf(stderr, "level %d built (%llu units), max distinct per coordinate so far %d\n", J,
                (unsigned long long)nunits, maxdistinct);
    }
    /* T is now level 16: units mod 3^16, 16 keys each */

    /* ---- streaming j = 17, 18 along the orbit ---- */
    const uint64_t M18 = P3[TOP], M17 = P3[J1], M16 = P3[J2];
    const uint64_t N = 2 * P3[J1];
    const uint64_t inv2 = (M18 + 1) / 2;
    const int B = 64;                                  /* ring size, > max d */
    const int dmax17 = 3 * J2 + 1 + DSLACK, dmax18 = 3 * J1 + 1 + DSLACK;
    if (dmax18 >= B) { fprintf(stderr, "ring too small\n"); return 1; }
    /* Y_m = V16((v_m - 1)/3 mod 3^16) [for V17 at v_n];  Z_m = V17((v_m - 1)/3 mod 3^17) [for V18 at v_n] */
    static key_t2 Yr[64][16], Zr[64][17];
    static char Yv[64], Zv[64];
    uint64_t pw17[80]; pw17[0] = 1; for (int d = 1; d <= dmax17; d++) pw17[d] = (pw17[d - 1] * 2) % M17;

    static uint64_t Dcnt[19 * 128];
    uint32_t *GAPcnt = calloc((size_t)19 * 128 * 19 * 128, sizeof(uint32_t));
    long ngaps = 0, ngaps_all = 0, interlace_viol = 0, diff_bad = 0;
    int maxden = 0;
    uint64_t v = 1;                                     /* v at position -B is 2^B mod M18 */
    for (int i = 0; i < B; i++) v = (v * 2) % M18;
    for (long n = -B; n < (long)N; n++) {
        int r = (int)(((n % B) + B) % B);
        /* Y_n */
        Yv[r] = 0; Zv[r] = 0;
        if (v % 3 == 1 && v % 9 != 1) {
            uint64_t u = (v - 1) / 3;                   /* < 3^17 */
            memcpy(Yr[r], T + uidx(u % M16) * J2, J2 * sizeof(key_t2));
            Yv[r] = 1;
            /* Z_n = V17(u mod 3^17) computed from the level-16 table */
            uint64_t w = u % M17;
            key_t2 best[20]; int bestd[20]; int any = 0;
            for (int d = 1; d <= dmax17; d++) {
                uint64_t x = (pw17[d] * w) % M17;
                if (x % 3 != 1 || x % 9 == 1) continue;
                uint64_t uu = (x - 1) / 3;             /* < 3^16 */
                key_t2 *src = T + uidx(uu) * J2;
                for (int k = 0; k < J2; k++) {
                    key_t2 c = src[k] + 128 + d;
                    if (!any || LG[c] > LG[best[k]]) { best[k] = c; bestd[k] = d; }
                }
                any = 1;
            }
            if (!any) { fprintf(stderr, "no legal d (Z)\n"); return 1; }
            for (int k = 0; k < J2; k++) if (bestd[k] > 3 * J2 + 1) need_big_d++;
            finish(best, J2, Zr[r]);
            Zv[r] = 1;
        }
        if (n >= 0) {
            /* V17(v_n) from Y_{n-d}, V18(v_n) from Z_{n-d} */
            key_t2 b17[20], b18[20]; int d17[20], d18[20]; int a17 = 0, a18 = 0;
            for (int d = 1; d <= dmax18; d++) {
                int rr = (int)((((n - d) % B) + B) % B);
                if (d <= dmax17 && Yv[rr]) {
                    for (int k = 0; k < J2; k++) { key_t2 c = Yr[rr][k] + 128 + d;
                        if (!a17 || LG[c] > LG[b17[k]]) { b17[k] = c; d17[k] = d; } }
                    a17 = 1;
                }
                if (Zv[rr]) {
                    for (int k = 0; k < J1; k++) { key_t2 c = Zr[rr][k] + 128 + d;
                        if (!a18 || LG[c] > LG[b18[k]]) { b18[k] = c; d18[k] = d; } }
                    a18 = 1;
                }
            }
            if (!a17 || !a18) { fprintf(stderr, "no legal d at n=%ld\n", n); return 1; }
            for (int k = 0; k < J2; k++) if (d17[k] > 3 * J2 + 1) need_big_d++;
            for (int k = 0; k < J1; k++) if (d18[k] > 3 * J1 + 1) need_big_d++;
            /* p = V18 without the inserted 1 = b18 (17 entries); q = V17 without it = b17 (16) + zero pad */
            double p[20], q[20]; key_t2 pk[20], qk[20];
            for (int k = 0; k < J1; k++) { pk[k] = b18[k]; p[k] = LG[b18[k]]; }
            for (int k = 0; k < J2; k++) { qk[k] = b17[k]; q[k] = LG[b17[k]]; }
            q[J2] = -1e300; qk[J2] = 0xFFFF;
            for (int k = 0; k < J1; k++) {
                if (q[k] > p[k]) interlace_viol++;
                if (k + 1 < J1 && p[k + 1] > q[k]) interlace_viol++;
            }
            /* nonempty intervals [q_k, p_k), in decreasing order */
            int first = -1, prev = -1;
            for (int k = 0; k < J1; k++) {
                if (!(q[k] < p[k])) continue;
                if (first < 0) { first = k; Dcnt[pk[k]]++; if (A(pk[k]) > maxden) maxden = A(pk[k]); }
                if (prev >= 0) {
                    ngaps_all++;
                    /* gap between larger [q_prev,p_prev) and smaller [q_k,p_k): [p_k, q_prev) */
                    if (p[k] < q[prev]) {
                        ngaps++;
                        GAPcnt[(size_t)pk[k] * (19 * 128) + qk[prev]]++;
                        if (A(pk[k]) > maxden) maxden = A(pk[k]);
                        if (A(qk[prev]) > maxden) maxden = A(qk[prev]);
                    }
                }
                prev = k;
            }
            if (first < 0) diff_bad++;
        }
        v = (v * inv2) % M18;
    }
    int nD = 0; for (int c = 0; c < 19 * 128; c++) nD += Dcnt[c] > 0;
    long nG = 0; for (size_t i = 0; i < (size_t)19 * 128 * 19 * 128; i++) nG += GAPcnt[i] > 0;
    const char *outp = argc > 3 ? argv[3] : "groups.csv";
    FILE *fo = fopen(outp, "w");
    fprintf(fo, "# n-4081108358 sec.4 grouped tables at c=3, Q=3^%d, written by Coda's tables.c; values 3^h/2^a\n", TOP);
    fprintf(fo, "# upper,h,a,residues  |  gap,h_l,a_l,h_p,a_p,residues  (gap [l,p): l = upper end of the smaller interval, p = lower end of the larger)\n");
    for (int c = 0; c < 19 * 128; c++) if (Dcnt[c]) fprintf(fo, "upper,%d,%d,%llu\n", H(c), A(c), (unsigned long long)Dcnt[c]);
    for (size_t i = 0; i < (size_t)19 * 128 * 19 * 128; i++) if (GAPcnt[i]) {
        int l = (int)(i / (19 * 128)), p = (int)(i % (19 * 128));
        fprintf(fo, "gap,%d,%d,%d,%d,%u\n", H(l), A(l), H(p), A(p), GAPcnt[i]); }
    fclose(fo);
    printf("TOP %d DSLACK %d\n", TOP, DSLACK);
    printf("max distinct entries per coordinate, j<=16: %d (at j=16: %d)\n", maxdistinct, maxdistinct16);
    printf("threshold bound violations (c/16)^(j-1)..(c/2)^(j-1), j<=16: %ld\n", bound_viol);
    printf("maxima needing d > 3j+1: %ld\n", need_big_d);
    printf("interlacing violations: %ld; residues with no nonempty interval: %ld\n", interlace_viol, diff_bad);
    printf("upper groups (distinct D): %d\n", nD);
    printf("gap groups (distinct (l,p)), nonempty gaps: %ld\n", nG);
    printf("gaps with multiplicity: nonempty %ld; all successive pairs %ld\n", ngaps, ngaps_all);
    printf("largest denominator exponent among D, l, p: %d\n", maxden);
    printf("residues processed: %llu\n", (unsigned long long)N);
    return 0;
}
