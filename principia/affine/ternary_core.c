/* C core of ternary_gen.gen_cell: the meet in the middle of ONE cell, many cells per process (line protocol).
 * stdin line : id k M nfree L ap maxnodes R npre p_1 .. p_npre      (R = residue mod 3^M, decimal, < 3^M)
 * stdout     : "W hi lo" (two 64-bit hex halves of the 128-bit odd-position mask) per candidate word, then
 *              "D id nodes truncated" ("E id" if the cell is out of range).  Python re-derives every word: a bug here
 * can only lose or add candidates, never make an unsound hop.  Arithmetic: __int128 (k <= 120, M <= 78). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef __int128 i128;
typedef struct { u128 key, mask; } ent;
static u128 P3[80];
static ent *tab[40]; static int tn[40];
static int K, M, NFREE, L, AP, H, GMAX;
static long long NODES, MAXN; static int TRUNC;
static u128 PREMASK; static char *outbuf; /* unused */

static int cmp(const void *a, const void *b) {
    const ent *x = a, *y = b;
    return x->key < y->key ? -1 : x->key > y->key ? 1 : 0;
}
static i128 fmod3(i128 r, u128 m) { i128 q = r % (i128)m; return q < 0 ? q + (i128)m : q; }
static void emit(u128 w) { printf("W %llx %llx\n", (unsigned long long)(w >> 64), (unsigned long long)w); }

static void lookup(int g, u128 key, u128 hmask) {
    ent *t = tab[g]; int lo = 0, hi = tn[g];
    while (lo < hi) { int m = (lo + hi) / 2; if (t[m].key < key) lo = m + 1; else hi = m; }
    for (; lo < tn[g] && t[lo].key == key; lo++) emit(PREMASK | (t[lo].mask << AP) | hmask);
}
static void dfs(i128 Rr, int depth, int hi, u128 hmask) {
    if (++NODES > MAXN) { TRUNC = 1; return; }
    int gneed = NFREE - depth;
    if (gneed >= 0 && gneed <= GMAX) {
        int e = M - depth; if (e < 0) e = 0;
        u128 key = e ? (u128)fmod3(Rr, P3[e]) : 0;
        if (e == 0) key = 0;
        lookup(gneed, key, hmask);
    }
    if (depth >= NFREE) return;
    if (depth < M) {
        int r3 = (int)fmod3(Rr, 3);
        if (r3 == 0) return;
        int par = r3 == 1 ? 0 : 1;
        int q = (hi % 2 == par) ? hi : hi - 1;
        for (; q >= H; q -= 2)
            dfs((Rr - ((i128)1 << q)) / 3, depth + 1, q - 1, hmask | ((u128)1 << q));
    } else {
        for (int q = hi; q >= H; q--)
            dfs(Rr, depth + 1, q - 1, hmask | ((u128)1 << q));
    }
}
static u128 parse(const char *s) { u128 v = 0; while (*s >= '0' && *s <= '9') v = v * 10 + (*s++ - '0'); return v; }

int main(void) {
    P3[0] = 1; for (int i = 1; i < 80; i++) P3[i] = P3[i - 1] * 3;
    char line[8192];
    while (fgets(line, sizeof line, stdin)) {
        long long id; char rs[64]; int npre; char *p = line; int n;
        if (sscanf(p, "%lld %d %d %d %d %d %lld %63s %d%n", &id, &K, &M, &NFREE, &L, &AP, &MAXN, rs, &npre, &n) < 9) continue;
        p += n;
        if (M > 78 || K > 120 || L > 20 || NFREE > 39) { printf("E %lld\n", id); fflush(stdout); continue; }
        u128 Lpre = 0; PREMASK = 0;
        for (int i = 0; i < npre; i++) { int q; sscanf(p, "%d%n", &q, &n); p += n; Lpre = 3 * Lpre + ((u128)1 << q); PREMASK |= (u128)1 << q; }
        H = AP + L; GMAX = L < NFREE ? L : NFREE;
        for (int g = 0; g <= GMAX; g++) { tn[g] = 0; }
        int cnt[40] = {0};
        for (unsigned m = 0; m < (1u << L); m++) { int pc = __builtin_popcount(m); if (pc <= GMAX) cnt[pc]++; }
        for (int g = 0; g <= GMAX; g++) { tab[g] = malloc((cnt[g] ? cnt[g] : 1) * sizeof(ent)); }
        for (unsigned m = 0; m < (1u << L); m++) {
            int pc = __builtin_popcount(m); if (pc > GMAX) continue;
            u128 v = Lpre;
            for (int q = 0; q < L; q++) if (m >> q & 1) v = 3 * v + ((u128)1 << (AP + q));
            int e = M - (NFREE - pc); if (e < 0) e = 0;
            tab[pc][tn[pc]].key = e ? v % P3[e] : 0;
            tab[pc][tn[pc]].mask = m; tn[pc]++;
        }
        for (int g = 0; g <= GMAX; g++) qsort(tab[g], tn[g], sizeof(ent), cmp);
        NODES = 0; TRUNC = 0;
        dfs((i128)parse(rs), 0, K - 1, 0);
        printf("D %lld %lld %d\n", id, NODES > MAXN ? MAXN : NODES, TRUNC); fflush(stdout);
        for (int g = 0; g <= GMAX; g++) free(tab[g]);
    }
    return 0;
}
