/* b01_forest.c -- exhaustive first-meeting forest of the B01 35-form graph (own code, Dingus93).
 *
 * Forms f(r) = a r + b (a a power of 3), left component vs right component, r = R0 + RS j.
 * Node (rho, h): the class r = rho + 2^h n.  State per form: T^h(f(r)) = A + 3^e n  (times a: e counts
 * log_3 of the full slope).  The node is PAID at clock h when some left and some right form have the
 * same (A, e), i.e. the same image as affine functions of n.  DFS over the bits of r, low bit first,
 * child 0 before child 1; a paid node is not split further.
 *
 * usage: b01_forest FORMS H P C [MASK|-] [emit]
 *   FORMS  text file written by b01_forest.py --forms   (nL nR R0 RS, then "a b" lines, left first)
 *   H      last clock;  P, C: only the subtree r = C mod 2^P
 *   MASK   raw 2^26-byte 29-clock bitmap to compare with at depth 29 (needs H >= 29), or -
 *   emit   print one line "j 2^h h" per minimal paid class with 29 < h <= H (j = least residue mod 2^h)
 * Summary on stderr.  Build: cc -O2 -o b01_forest b01_forest.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef __int128 i128;
#define MAXF 64
#define MAXH 44
static int nL, nR, nF, H, emit;
static i128 P3[120];
static uint64_t R0, RS, RSinv;
static unsigned char *mask;
static uint64_t minimal[MAXH + 2], openH, open29, bad_paid_not_mask, bad_mask_not_paid;
static i128 SA[MAXH + 2][MAXF];
static int SE[MAXH + 2][MAXF];

static inline int meets(const i128 *A, const int *e) {
    uint64_t lo[MAXF]; int hit = 0;
    for (int i = 0; i < nF; i++) lo[i] = (uint64_t)A[i];
    for (int i = 0; i < nL; i++) {            /* branch-free prefilter on the low words */
        uint64_t x = lo[i]; int any = 0;
        for (int l = nL; l < nF; l++) any |= (lo[l] == x);
        hit |= any;
    }
    if (!hit) return 0;
    for (int i = 0; i < nL; i++)
        for (int l = nL; l < nF; l++)
            if (A[l] == A[i] && e[l] == e[i]) return 1;
    return 0;
}
static inline void child(const i128 *A, const int *e, int c, i128 *A2, int *e2) {
    for (int i = 0; i < nF; i++) {
        i128 v = A[i] + (c ? P3[e[i]] : 0);
        int odd = (int)(v & 1);
        A2[i] = odd ? (3 * v + 1) >> 1 : v >> 1;
        e2[i] = e[i] + odd;
    }
}
static inline int maskbit(uint64_t r) {
    uint64_t pos = (r & 0x1FFFF) * 4096 + (r >> 17);
    return (mask[pos >> 3] >> (pos & 7)) & 1;
}
static void check_paid_below(uint64_t rho, int h) { /* class paid at clock h <= 29: all bits below must be set */
    uint64_t cnt = 1ULL << (29 - h);
    for (uint64_t u = 0; u < cnt; u++)
        if (!maskbit(rho + (u << h))) bad_paid_not_mask++;
}
static void dfs(uint64_t rho, int h) {
    if (h == 29) { open29++; if (mask && maskbit(rho)) bad_mask_not_paid++; }
    if (h == H) { openH++; return; }
    for (int c = 0; c < 2; c++) {
        uint64_t r2 = rho | ((uint64_t)c << h);
        child(SA[h], SE[h], c, SA[h + 1], SE[h + 1]);
        if (meets(SA[h + 1], SE[h + 1])) {
            minimal[h + 1]++;
            if (h + 1 <= 29) { if (mask) check_paid_below(r2, h + 1); }
            else if (emit) {
                uint64_t m = (h + 1 == 64) ? ~0ULL : ((1ULL << (h + 1)) - 1);
                printf("%llu %llu %d\n", (unsigned long long)(((r2 - R0) * RSinv) & m), (unsigned long long)(m + 1), h + 1);
            }
        } else dfs(r2, h + 1);
    }
}
int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: b01_forest FORMS H P C [MASK|-] [emit]\n"); return 2; }
    FILE *f = fopen(argv[1], "r"); if (!f) { perror("forms"); return 2; }
    unsigned long long r0, rs; long long a, b;
    if (fscanf(f, "%d %d %llu %llu", &nL, &nR, &r0, &rs) != 4) return 2;
    R0 = r0; RS = rs; nF = nL + nR; if (nF > MAXF) return 2;
    P3[0] = 1; for (int i = 1; i < 120; i++) P3[i] = (i < 78) ? P3[i - 1] * 3 : 0;
    H = atoi(argv[2]); int P = atoi(argv[3]); uint64_t C = strtoull(argv[4], 0, 10);
    if (H > MAXH || P > H) { fprintf(stderr, "H <= %d, P <= H\n", MAXH); return 2; }
    for (int i = 0; i < nF; i++) {
        if (fscanf(f, "%lld %lld", &a, &b) != 2) return 2;
        int e = 0; long long t = a; while (t % 3 == 0) { t /= 3; e++; } if (t != 1) return 2;
        SA[0][i] = (i128)b; SE[0][i] = e;   /* at h = 0: f = b + 3^e n with n = r */
    }
    fclose(f);
    RSinv = RS; for (int i = 0; i < 6; i++) RSinv *= 2 - RS * RSinv;   /* inverse mod 2^64 */
    if (argc > 5 && strcmp(argv[5], "-") && H >= 29) {
        mask = malloc(1 << 26); FILE *g = fopen(argv[5], "rb");
        if (!g || fread(mask, 1, 1 << 26, g) != (1 << 26)) { fprintf(stderr, "mask read failed\n"); return 2; }
        fclose(g);
    }
    emit = argc > 6 && !strcmp(argv[6], "emit");
    static char obuf[1 << 22]; setvbuf(stdout, obuf, _IOFBF, sizeof obuf);
    /* walk the prefix */
    int closed = -1; uint64_t rho = 0;
    if (meets(SA[0], SE[0])) closed = 0;
    for (int h = 0; h < P && closed < 0; h++) {
        int c = (int)((C >> h) & 1); rho |= (uint64_t)c << h;
        child(SA[h], SE[h], c, SA[h + 1], SE[h + 1]);
        if (meets(SA[h + 1], SE[h + 1])) closed = h + 1;
    }
    if (closed >= 0) {
        fprintf(stderr, "prefix r=%llu mod 2^%d already paid at clock %d\n", (unsigned long long)C, P, closed);
        if (mask) { uint64_t cnt = 1ULL << (29 - P); for (uint64_t u = 0; u < cnt; u++) if (!maskbit(C + (u << P))) bad_paid_not_mask++; }
    } else dfs(rho, P);
    fflush(stdout);
    fprintf(stderr, "summary H=%d prefix r=%llu mod 2^%d\n", H, (unsigned long long)C, P);
    for (int h = 0; h <= H; h++) if (minimal[h]) fprintf(stderr, "minimal[%d] %llu\n", h, (unsigned long long)minimal[h]);
    fprintf(stderr, "open at %d: %llu\n", H, (unsigned long long)openH);
    if (H >= 29) fprintf(stderr, "open at 29: %llu\n", (unsigned long long)open29);
    if (mask) fprintf(stderr, "mask compare at 29: paid-here-not-in-mask %llu, in-mask-not-paid-here %llu\n",
                      (unsigned long long)bad_paid_not_mask, (unsigned long long)bad_mask_not_paid);
    return 0;
}
