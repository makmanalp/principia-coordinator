// stay.c -- level-stay counts for the map T_d(x) = (3x+d)/2^v on odd x (stdlib C, exact integers).
// delta_j = j*log2(3) - s_j (s_j = sum of the first j exponents).  stay(y) = largest m with
// max_{j<=m} delta_j - min_{j<=m} delta_j < 2 (the orbit segment y..T^m(y) is "two-level": it stays in a
// factor-4 band).  Prints S_m = #{odd y in [2^k, 2^(k+1)) : stay(y) >= m}.
// mode "brute": direct loop over y.  mode "tree": DFS over admissible exponent words while the word is
// decided by y mod 2^(s+1) <= 2^k, then direct simulation of the single y left in each class.
// usage: stay brute|tree k d [cap]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;
static const double SIG = 1.5849625007211561814537389439478;
static int K, CAP = 4000; static long long D;
static u64 ge[4100];      /* ge[m] = number of y with stay >= m */
static u64 leaves = 0, nodes = 0;
static u64 best_y = 0; static int best_m = -1;

static int stay_of(u64 y) {
    u128 x = y; double dl = 0, lo = 0, hi = 0; int m = 0;
    while (m < CAP) {
        u128 t = 3 * x + (u128)D;
        int v = 0; while (!(t & 1)) { t >>= 1; v++; }
        x = t; dl += SIG - v;
        if (dl < lo) lo = dl; if (dl > hi) hi = dl;
        if (hi - lo >= 2.0) break;
        m++;
    }
    return m;
}
static void add_leaf(u64 y, int from) {
    int m = stay_of(y); leaves++;
    for (int i = from; i <= m; i++) ge[i]++;
    if (m > best_m) { best_m = m; best_y = y; }
}
/* node: y = r mod 2^(s+1), word of length j, xj = T^j(r) (odd), p3 = 3^j */
static void dfs(int j, int s, u64 r, u128 xj, u128 p3, double dl, double lo, double hi) {
    nodes++;
    /* all y = r mod 2^(s+1) in [2^k,2^(k+1)) have stay >= j : 2^(k-s-1) of them (s+1 <= k) */
    ge[j] += (u64)1 << (K - s - 1);
    for (int e = 1; e <= 3; e++) {
        double nd = dl + SIG - e, nlo = nd < lo ? nd : lo, nhi = nd > hi ? nd : hi;
        if (nhi - nlo >= 2.0) continue;
        u64 mod = (u64)1 << (e + 1);
        /* need 3*x + D = 2^e mod 2^(e+1) : x = xi mod 2^(e+1) */
        long long tgt = (((long long)1 << e) - D) % (long long)mod; if (tgt < 0) tgt += mod;
        u64 xi = ((u64)tgt * 11) & (mod - 1);            /* 3^-1 = 11 mod 16 */
        u64 diff = (xi - (u64)(xj & (mod - 1))) & (mod - 1);   /* even */
        u64 inv3j = (j & 1) ? 3 : 1;                           /* 3^-j mod 8 */
        u64 q0 = ((diff >> 1) * inv3j) & (((u64)1 << e) - 1);
        u64 r2 = r + (((u64)1 << (s + 1)) * q0);
        u128 x2 = xj + 2 * p3 * q0;
        u128 t = 3 * x2 + (u128)D;
        if ((t & ((((u128)1) << (e + 1)) - 1)) != (((u128)1) << e)) { fprintf(stderr, "valuation bug\n"); exit(1); }
        int s2 = s + e;
        if (s2 + 1 <= K) dfs(j + 1, s2, r2, t >> e, p3 * 3, nd, nlo, nhi);
        else {
            /* modulus 2^(s2+1) >= 2^(K+1): classes y = r2 mod 2^(s2+1); r2 < 2^(s2+1).  y in range iff r2 in range */
            if (r2 >= ((u64)1 << K) && r2 < ((u64)1 << (K + 1))) add_leaf(r2, j + 1);
        }
    }
}
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage\n"); return 2; }
    K = atoi(argv[2]); D = atoll(argv[3]); if (argc > 4) CAP = atoi(argv[4]);
    if (!strcmp(argv[1], "brute")) {
        for (u64 y = ((u64)1 << K) + 1; y < ((u64)1 << (K + 1)); y += 2) add_leaf(y, 0);
    } else {
        dfs(0, 0, 1, 1, 1, 0.0, 0.0, 0.0);
    }
    int mx = 0; for (int i = 0; i <= CAP; i++) if (ge[i]) mx = i;
    printf("k=%d d=%lld mode=%s nodes=%llu leaves=%llu max_stay=%d at y=%llu%s\n", K, D, argv[1],
           (unsigned long long)nodes, (unsigned long long)leaves, best_m, (unsigned long long)best_y, mx >= CAP ? " (CAP hit)" : "");
    printf("S:");
    for (int i = 0; i <= mx && i <= 400; i++) printf(" %llu", (unsigned long long)ge[i]);
    printf("\n");
    return 0;
}
