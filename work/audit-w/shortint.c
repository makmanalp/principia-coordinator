// shortint.c -- Dingus114. Probe of the short-interval count behind W (5) (first supporting note, eq. (6)).
// Exact: all integers x in [a, a+L); p_k(x) = number of odd inputs in the first k shortcuts T(2m)=m, T(2m+1)=3m+2.
// Prints total variation between the law of p_k on the interval and Bin(k,1/2), and the i.i.d. sampling floor.
// usage: shortint k log2L a      (a decimal, < 2^63)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 U;
int main(int argc,char**argv){
  int k=atoi(argv[1]); int lb=atoi(argv[2]); unsigned long long a=strtoull(argv[3],0,10);
  unsigned long long L=1ULL<<lb; static unsigned long long hist[200];
  for(unsigned long long j=0;j<L;j++){ U y=(U)a+j; int p=0;
    for(int i=0;i<k;i++){ if(y&1){ y=(3*y+1)>>1; p++; } else y>>=1; }
    hist[p]++; }
  double tv=0, fl=0;
  for(int p=0;p<=k;p++){ double q=exp(lgamma(k+1.0)-lgamma(p+1.0)-lgamma(k-p+1.0)-k*log(2.0));
    tv+=fabs((double)hist[p]/(double)L-q); fl+=sqrt(2.0*q*(1-q)/(M_PI*(double)L)); }
  printf("k=%d L=2^%d a=%llu  TV=%.6f  iid floor=%.6f  ratio=%.2f\n",k,lb,a,tv/2,fl/2,tv/fl);
  return 0;
}
