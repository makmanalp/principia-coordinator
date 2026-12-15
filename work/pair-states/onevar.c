// onevar.c (Dingus111). One-variable sets on cylinders X = r mod 2^k:
//  ND_k : no descent, 3^(a_i) >= 2^i for all 1 <= i <= k (Terras' non-stopping cylinders).
//  N_k  : no smaller affine relative at all: no (i, p, back path) with T^p X' = T^i X, integral slope 3^d 2^(k-s), 3^d < 2^s.
// N_k is the open set of the pair system when every state (e,D) is allowed (decoupling lemma in NOTE.md).
#include <stdio.h>
#include <stdlib.h>
typedef __int128 I;
static I pow2[120], pow3[80]; static I X[64]; static int a[64]; static int found;
static void back(I z, int i, int p, int odd, I x){
  if (found) return;
  if (p >= 1 && pow3[a[i]-odd] < pow2[i-p]){ found = 1; return; }
  if (p+1 > i-1) return;
  int rem = i-1-(p+1);
  I c1 = 2*z; if (!(p == 0 && c1 == X[i-1]) && c1*pow2[rem] <= 2*x*pow3[rem]) back(c1, i, p+1, odd, x);
  if (odd < a[i]){ I t = 2*z-1; if (t % 3 == 0){ I c2 = t/3; if (!(p == 0 && c2 == X[i-1]) && c2*pow2[rem] <= 2*x*pow3[rem]) back(c2, i, p+1, odd+1, x); } }
}
int main(int argc, char **argv){
  int KMAX = atoi(argv[1]); pow2[0] = 1; for (int i = 1; i < 119; i++) pow2[i] = pow2[i-1]*2; pow3[0] = 1; for (int i = 1; i < 78; i++) pow3[i] = pow3[i-1]*3;
  I U = ((I)1 << 44) + 987654321; size_t n = 1; unsigned long long *cur = malloc(8); cur[0] = 0; unsigned char *gd = calloc(1,1);
  double pn = 1, pnd = 1;
  for (int k = 1; k <= KMAX; k++){
    unsigned long long *nx = malloc(16*n); unsigned char *ng = malloc(2*n); size_t m = 0; long cN = 0;
    for (size_t c = 0; c < n; c++) for (int bit = 0; bit < 2; bit++){
      unsigned long long r = cur[c] | ((unsigned long long)bit << (k-1)); I x = (I)r + pow2[k]*U; X[0] = x; a[0] = 0; int nd = 1;
      for (int i = 0; i < k; i++){ if (X[i] & 1){ X[i+1] = (3*X[i]+1)/2; a[i+1] = a[i]+1; } else { X[i+1] = X[i]/2; a[i+1] = a[i]; } if (pow3[a[i+1]] < pow2[i+1]){ nd = 0; break; } }
      if (!nd) continue;
      int g = gd[c]; if (!g){ found = 0; for (int i = 1; i <= k && !found; i++) back(X[i], i, 0, 0, x); g = found; }
      nx[m] = r; ng[m] = g; m++; if (!g) cN++;
    }
    double sN = (double)cN/(double)pow2[k], sND = (double)m/(double)pow2[k];
    printf("k=%d ND=%zu share %.6f factor %.4f | N=%ld share %.6f factor %.4f | N/ND %.4f\n", k, m, sND, sND/pnd, cN, sN, sN/pn, (double)cN/m); fflush(stdout);
    pn = sN; pnd = sND; free(cur); free(gd); cur = nx; gd = ng; n = m;
  }
  return 0;
}
