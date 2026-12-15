// shortint2.c -- Dingus114. p_k(x) depends only on x mod 2^k, so "any location" means any a mod 2^k.
// Aligned locations a = j*L, j < 2^(k-lb): all of them (N=0) or N pseudo-random ones. Prints min/mean/max TV to Bin(k,1/2).
// usage: shortint2 k log2L N
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 U;
int main(int argc,char**argv){
  int k=atoi(argv[1]); int lb=atoi(argv[2]); long N=atol(argv[3]);
  unsigned long long L=1ULL<<lb, J=1ULL<<(k-lb); double q[200];
  for(int p=0;p<=k;p++) q[p]=exp(lgamma(k+1.0)-lgamma(p+1.0)-lgamma(k-p+1.0)-k*log(2.0));
  unsigned long long s=88172645463325252ULL; long cnt=(N==0)?(long)J:N; double mn=9,mx=0,sum=0; unsigned long long argmx=0;
  for(long c=0;c<cnt;c++){ unsigned long long j; if(N==0) j=c; else { s^=s<<13; s^=s>>7; s^=s<<17; j=s%J; }
    static unsigned long long hist[200]; for(int p=0;p<=k;p++)hist[p]=0;
    U a=(U)j*L;
    for(unsigned long long i=0;i<L;i++){ U y=a+i; int p=0; for(int t=0;t<k;t++){ if(y&1){ y=(3*y+1)>>1; p++; } else y>>=1; } hist[p]++; }
    double tv=0; for(int p=0;p<=k;p++) tv+=fabs((double)hist[p]/(double)L-q[p]); tv/=2;
    if(tv<mn)mn=tv; if(tv>mx){mx=tv;argmx=j;} sum+=tv; }
  double fl=0; for(int p=0;p<=k;p++) fl+=sqrt(2.0*q[p]*(1-q[p])/(M_PI*(double)L)); fl/=2;
  printf("k=%d L=2^%d locations=%ld%s  TV min=%.5f mean=%.5f max=%.5f (j=%llu)  iid floor=%.5f\n",k,lb,cnt,N==0?" (all aligned)":" (random aligned)",mn,sum/cnt,mx,argmx,fl);
  return 0;
}
