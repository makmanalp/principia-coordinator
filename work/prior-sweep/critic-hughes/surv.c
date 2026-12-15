// Count x in [2^K, 2^(K+1)) by stopping time sigma_q(x) = min{u>=1: T_q^u x < x}, capped at 2K+1.
// Also Hughes' fixed-height set: T^i x >= ceil(2^((1-e)K)) (we use the barrier L passed in) for 0<=i<=u.
// usage: surv K q   -> prints hist of min(sigma, 2K+1) and fixed-barrier exit times
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
typedef __int128 i128;
int main(int argc,char**argv){
  int K=atoi(argv[1]); long q=atol(argv[2]);
  int cap=2*K+1;
  static uint64_t hist[400], histB[400];
  uint64_t lo=1ULL<<K, hi=1ULL<<(K+1);
  // barrier for Hughes set: 2^((1-e)K) with e=1e-7 ; for K<=40 this is lo*(1-6.9e-8*K) ; use floor
  long double bar_ld = (long double)lo * __builtin_powl(2.0L, -1e-7L*K);
  uint64_t bar=(uint64_t)__builtin_ceill(bar_ld);
  for(uint64_t x=lo;x<hi;x++){
    i128 y=x; int s=cap, sB=cap; int gotS=0, gotB=0;
    for(int u=1;u<=cap-1;u++){
      if(y&1) y=(3*y+q)/2; else y/=2;   // exact: 3y+q even when y odd, q odd
      if(!gotS && y<(i128)x){s=u;gotS=1;}
      if(!gotB && y<(i128)bar){sB=u;gotB=1;}
      if(gotS&&gotB)break;
    }
    hist[s]++; histB[sB]++;
  }
  printf("K %d q %ld bar %llu\n",K,q,(unsigned long long)bar);
  // cumulative survivors: N(u)=#{sigma>u}
  uint64_t tot=hi-lo, c=tot, cB=tot;
  for(int u=1;u<=cap-1;u++){ c-=hist[u]; cB-=histB[u]; printf("%d %llu %llu\n",u,(unsigned long long)c,(unsigned long long)cB);}
  return 0;
}
