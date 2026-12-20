/* Pandoro200: fast version of layers_ref.py (same recursion, sorted uint64 arrays).
   U_{k+1,t} = U_{k,t} union ((3 U_{k,t-1} + 2^k) mod 3^t); N_k = sum_t |U_{k,t}|.
   (3x + c) mod 3^t over sorted x is a rotation, so the new part is sorted after one split.
   Usage: ./layers KMAX   prints "k N_k |U_0| |U_1| ... |U_k|" per depth. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
static u64 *U[64]; static size_t n[64];
int main(int argc, char **argv) {
  int kmax = atoi(argv[1]);
  u64 p3[64]; p3[0] = 1; for (int i = 1; i < 64; i++) p3[i] = p3[i-1] * 3;
  U[0] = malloc(8); U[0][0] = 0; n[0] = 1;
  for (int k = 0; k < kmax; k++) {
    for (int t = k + 1; t >= 1; t--) {
      u64 mod = p3[t];
      size_t na = n[t], nb = n[t-1];
      if (na == 2 * p3[t-1]) continue;            /* saturated: all units mod 3^t */
      u64 c = 1; for (int i = 0; i < k; i++) c = (c * 2) % mod;   /* 2^k mod 3^t */
      u64 *A = U[t], *X = U[t-1];
      size_t s = 0, lo = 0, hi = nb;                /* first x with 3x + c >= mod */
      while (lo < hi) { size_t m = (lo + hi) / 2; if (3 * X[m] + c >= mod) hi = m; else lo = m + 1; }
      s = lo;
      u64 *R = malloc(8 * (na + nb + 1)); size_t nr = 0, i = 0, j = 0;
      while (i < na || j < nb) {
        u64 b = 0; int hb = j < nb;
        if (hb) { size_t jj = (j < nb - s) ? s + j : j - (nb - s); b = 3 * X[jj] + c; if (b >= mod) b -= mod; }
        u64 v;
        if (i < na && (!hb || A[i] <= b)) { v = A[i]; if (hb && A[i] == b) j++; i++; }
        else { v = b; j++; }
        if (nr == 0 || R[nr-1] != v) R[nr++] = v;
      }
      free(A); U[t] = realloc(R, 8 * (nr ? nr : 1)); n[t] = nr;
    }
    u64 N = 0; for (int t = 0; t <= k + 1; t++) N += n[t];
    printf("%d %llu", k + 1, (unsigned long long)N);
    for (int t = 0; t <= k + 1; t++) printf(" %zu", n[t]);
    printf("\n"); fflush(stdout);
  }
  return 0;
}
