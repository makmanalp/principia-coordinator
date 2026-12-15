/* B19 row 4 shard count, fast version (own implementation from ROW4-SPEC.md; kolpakov package is DATA).
 *
 * usage: b19_fast GRID.txt R K0 K1 [--literal] [--dump FILE] [--list N] [--drop-mask I] [--bump-form J DELTA]
 *   GRID.txt = the gunzipped table (gzip -dc GRID.tsv.gz); row 4 is its fifth line.
 * prints: 1024+R 29 #OLD #NEW k K0 K1   (counts over K0 <= k < K1, t = R + 256 k)
 *
 * Default mode uses two exact identities for x = q*2^D + l (0 <= l < 2^D), o = number of odd steps of l:
 *     T^D(x) = T^D(l) + 3^o q,        T^D(x + 3^e 2^D) = T^D(x) + 3^(o+e),
 * so the D steps run in 64 bits (l < 2^37, T^i(l) < 3^37 < 2^59) and the second entry of E_j is one addition.
 * --literal instead iterates T on the 128-bit integers F_j(t) and F_j(t + 2^D) themselves (slow; cross-check).
 * Sizes: F_j(t+2^D) < 2^50 + 3^31 2^38 < 2^88, T^i of it < 2^88 (3/2)^37 + 1 < 2^110, 3^(o+e) <= 3^68 < 2^108.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;
#define MAXF 32
#define MAXM 100000

static u64 fa[MAXF]; static int fe[MAXF];
static u64 malpha[MAXM], mmod[MAXM];
static int comp[MAXF];
static u128 pow3[81];

static long long rd(FILE *f) { long long v; if (fscanf(f, "%lld", &v) != 1) { fprintf(stderr, "parse error\n"); exit(2); } return v; }

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage\n"); return 2; }
    int literal = 0, nlist = 0, drop = -1, bumpj = -1; long long bumpd = 0; const char *dump = NULL;
    for (int i = 5; i < argc; i++) {
        if (!strcmp(argv[i], "--literal")) literal = 1;
        else if (!strcmp(argv[i], "--dump")) dump = argv[++i];
        else if (!strcmp(argv[i], "--list")) nlist = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--drop-mask")) drop = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--bump-form")) { bumpj = atoi(argv[++i]); bumpd = atoll(argv[++i]); }
        else { fprintf(stderr, "bad arg %s\n", argv[i]); return 2; }
    }
    FILE *f = fopen(argv[1], "r"); if (!f) { perror("grid"); return 2; }
    int c, nl = 0; while (nl < 4 && (c = fgetc(f)) != EOF) if (c == '\n') nl++;   /* skip rows 0..3 */
    long long row = rd(f); int D = (int)rd(f), nf = (int)rd(f), flag = (int)rd(f), nports = (int)rd(f);
    if (row != 4 || nf > MAXF || D > 40) { fprintf(stderr, "unexpected header\n"); return 2; }
    for (int j = 0; j < nf; j++) { fa[j] = (u64)rd(f); fe[j] = (int)rd(f); }
    long long nm = rd(f); if (nm > MAXM) return 2;
    long long nm2 = 0;
    for (long long i = 0; i < nm; i++) { u64 a = (u64)rd(f), m = (u64)rd(f); if (i == drop) continue; malpha[nm2] = a; mmod[nm2] = m; nm2++; }
    int ncomp = (int)rd(f), lower = (int)rd(f), upper = (int)rd(f);
    for (int j = nports; j < nf; j++) comp[j] = (int)rd(f);
    fclose(f);
    if (bumpj >= 0) fa[bumpj] = (u64)((long long)fa[bumpj] + bumpd);
    pow3[0] = 1; for (int i = 1; i <= 80; i++) pow3[i] = pow3[i-1] * 3;

    long long r = atoll(argv[2]), k0 = atoll(argv[3]), k1 = atoll(argv[4]);
    long long n = k1 - k0;
    unsigned char *cls = calloc((size_t)n, 1);   /* 0 unpaid, 1 old, 2 new */
    /* old masks: t = r + 256 k = alpha mod m */
    for (long long i = 0; i < nm2; i++) {
        u64 a = malpha[i], m = mmod[i];
        if (m & (m - 1)) { fprintf(stderr, "mask not power of two\n"); return 2; }
        u64 mm = m < 256 ? m : 256;
        if ((a % mm) != ((u64)r % mm)) continue;
        if (m <= 256) { memset(cls, 1, (size_t)n); continue; }
        long long M = (long long)(m / 256);
        long long diff = (long long)a - r;                 /* divisible by 256 */
        if (diff % 256) { fprintf(stderr, "internal\n"); return 2; }
        long long q = ((diff / 256) % M + M) % M;
        long long k = q + ((k0 - q + M - 1) / M) * M;      /* first k >= k0 with k = q mod M (k0 >= q - M + 1 always) */
        if (k0 < q) k = q;
        for (; k < k1; k += M) cls[k - k0] = 1;
    }
    const u64 lowmask = ((u64)1 << D) - 1;
    long long old = 0, nw = 0;
    u128 E1[MAXF], E2[MAXF];
    int par[MAXF];
    for (long long k = k0; k < k1; k++) {
        if (cls[k - k0]) { old++; continue; }
        u128 t = (u128)r + (u128)256 * (u128)k;
        for (int j = 0; j < nf; j++) {
            u128 x = (u128)fa[j] + pow3[fe[j]] * t;
            if (literal) {
                u128 y = x, z = (u128)fa[j] + pow3[fe[j]] * (t + ((u128)1 << D));
                for (int s = 0; s < D; s++) {
                    y = (y & 1) ? (3 * y + 1) / 2 : y / 2;
                    z = (z & 1) ? (3 * z + 1) / 2 : z / 2;
                }
                E1[j] = y; E2[j] = z;
            } else {
                u64 l = (u64)x & lowmask; int o = 0;
                for (int s = 0; s < D; s++) {
                    u64 b = l & 1;
                    l = (l + ((l << 1) & (0 - b)) + b) >> 1;   /* odd: (3l+1)/2, even: l/2 */
                    o += (int)b;
                }
                u128 y = (u128)l + pow3[o] * (x >> D);
                E1[j] = y; E2[j] = y + pow3[o + fe[j]];
            }
        }
        int hit = 0;
        if (flag && E1[0] == E1[1] && E2[0] == E2[1]) hit = 1;
        if (!hit) {
            for (int v = 0; v < ncomp; v++) par[v] = v;
            for (int i = nports; i < nf; i++)
                for (int j = i + 1; j < nf; j++)
                    if (E1[i] == E1[j] && E2[i] == E2[j]) {
                        int a = comp[i], b = comp[j];
                        while (par[a] != a) a = par[a];
                        while (par[b] != b) b = par[b];
                        if (a != b) par[a] = b;
                    }
            int a = lower, b = upper;
            while (par[a] != a) a = par[a];
            while (par[b] != b) b = par[b];
            hit = (a == b);
        }
        if (hit) { nw++; cls[k - k0] = 2; }
    }
    printf("%lld 29 %lld %lld k %lld %lld\n", 256 * row + r, old, nw, k0, k1);
    if (nlist) {
        for (int want = 2; want >= 0; want -= 2) {
            printf(want == 2 ? "first_new_k" : "first_unpaid_k");
            int got = 0;
            for (long long i = 0; i < n && got < nlist; i++) if (cls[i] == want) { printf(" %lld", k0 + i); got++; }
            printf("\n");
        }
    }
    if (dump) { FILE *g = fopen(dump, "wb"); fwrite(cls, 1, (size_t)n, g); fclose(g); }
    return 0;
}
