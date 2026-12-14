/* Donor search for the owner S(t) = 833545882162 + 2^29*3^7 t (B14, issuer 4244).  Dingus79.  Exact integers (unsigned __int128).
   Backward DFS over the inverse shortcut tree from a target form X0 + 3^J t (the owner arm at source clock 29):
   n -> 2n always; n -> (2n-1)/3 when the constant is 2 mod 3 and a trit of the slope is left.
   At depth k the node is a form a + 2^k 3^j t with T^k(a + 2^k 3^j t) = X0 + 3^J t.
   Straight candidate: a = 1 mod 9, j >= 2, then check T^k(9a-1) = Y0 with one more odd step than the lower word (slope match).
   Crossed candidate: a = 8 mod 9, j >= 2, D = (a+1)/9, check T^k(D) = Y0 with odd count o - 1 + ... (slope match), see code.
   Output lines: orient k o a j   (a = constant of the arm that meets X; D = a or (a+1)/9).
   Usage: donors X0 J Y0 JY KMAX [minj] [filter: 0 all, 1 row 314 (D = 82 mod 288), 2 companion five (D = 2098 mod 2304)]   (arm X = X0 + 3^J t, other arm Y = Y0 + 3^JY t). */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static u128 X0, Y0; static int J, JY, KMAX, MINJ = 2; static unsigned long long nodes = 0, cnt[2]; static int R314 = 0;
static void pr(u128 v){ char b[64]; int i = 63; b[i] = 0; if(!v) b[--i] = '0'; while(v){ b[--i] = '0' + (int)(v % 10); v /= 10; } fputs(b + i, stdout); }
static u128 rd(const char *s){ u128 v = 0; while(*s) v = v * 10 + (*s++ - '0'); return v; }
static int fwd(u128 n, int k, u128 *out){ int o = 0; for(int i = 0; i < k; i++){ if(n & 1){ if(n > ((u128)1 << 125)) return -1; n = (3 * n + 1) >> 1; o++; } else n >>= 1; } *out = n; return o; }
static void rec(u128 a, int k, int j, int o){
  nodes++;
  if(j >= MINJ && k > 0){
    int r = (int)(a % 9);
    if(r == 1){            /* straight: D = a; upper arm 9a-1, slope 9*2^k*3^j -> 3^(j+2+o') must be 3^JY */
      u128 e; int o2 = fwd(9 * a - 1, k, &e);
      if(o2 >= 0 && e == Y0 && j + 2 + o2 == JY){ cnt[0]++; if(!R314 || (R314 == 1 && a % 288 == 82) || (R314 == 2 && a % 2304 == 2098)){ printf("S %d %d ", k, o); pr(a); printf(" %d\n", j); } }
    } else if(r == 8){     /* crossed: 9D-1 = a; lower arm D = (a+1)/9, slope 2^k*3^(j-2) -> 3^(j-2+o') must be 3^JY */
      u128 e; int o2 = fwd((a + 1) / 9, k, &e);
      if(o2 >= 0 && e == Y0 && j - 2 + o2 == JY){ cnt[1]++; if(!R314 || (R314 == 1 && ((a + 1) / 9) % 288 == 82) || (R314 == 2 && ((a + 1) / 9) % 2304 == 2098)){ printf("X %d %d ", k, o); pr(a); printf(" %d\n", j); } }
    }
  }
  if(k == KMAX) return;
  rec(2 * a, k + 1, j, o);
  if(j > MINJ && a % 3 == 2) rec((2 * a - 1) / 3, k + 1, j - 1, o + 1);   /* j below MINJ can never be reported */
}
int main(int argc, char **argv){
  X0 = rd(argv[1]); J = atoi(argv[2]); Y0 = rd(argv[3]); JY = atoi(argv[4]); KMAX = atoi(argv[5]); if(argc > 6) MINJ = atoi(argv[6]); if(argc > 7) R314 = atoi(argv[7]);
  rec(X0, 0, J, 0);
  fprintf(stderr, "nodes %llu straight %llu crossed %llu\n", nodes, cnt[0], cnt[1]); return 0;
}
