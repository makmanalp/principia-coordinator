// Empirical fibre counts of the projection p(x) (last maximizer of s_i - 7i/4 over 0<=i<h(x)) for odd x <= N.
// Prints cumulative counts for small v at checkpoints N = 2^k * (8+t)/8.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define MAXV 400
int main(int argc,char**argv){
  int K=atoi(argv[1]); // max exponent; N_max = 2^K*15/8 < 2^(K+1)
  uint64_t NM=((uint64_t)1<<(K+1));
  uint64_t half=NM/2+1;
  int32_t *M=malloc(sizeof(int32_t)*half); uint16_t *P=malloc(sizeof(uint16_t)*half);
  static uint64_t cnt[MAXV+1];
  uint64_t stk[4000]; int sa[4000];
  // checkpoints
  uint64_t cps[400]; int nc=0;
  for(int k=10;k<=K;k++) for(int t=0;t<8;t++){ cps[nc++]=((uint64_t)1<<k)*(8+t)/8; }
  int ci=0;
  for(uint64_t x=3;x<NM;x+=2){
    // follow orbit until value < x (memoized) or 1
    int n=0; uint64_t y=x;
    while(1){
      uint64_t z=3*y+1; int a=__builtin_ctzll(z); z>>=a;
      stk[n]=y; sa[n]=a; n++;
      if(z==1 || z<x){ y=z; break;} y=z;
    }
    // y is terminal: 1 or memoized
    int32_t Mz=0; uint64_t pz=0; int zone = (y==1);
    if(!zone){ Mz=M[y>>1]; pz=P[y>>1]; }
    for(int i=n-1;i>=0;i--){
      int32_t Mi; uint64_t pi;
      if(zone){ Mi=0; pi=stk[i]; zone=0; }
      else { int32_t val=4*sa[i]-7+Mz; if(val>=0){Mi=val; pi=pz;} else {Mi=0; pi=stk[i];} }
      if(stk[i]<x || i==0){ /* only i==0 is new memo below NM; others above x */ }
      Mz=Mi; pz=(pi<65536)?pi:0;
    }
    M[x>>1]=Mz; P[x>>1]=(uint16_t)pz;
    if(pz>0 && pz<=MAXV) cnt[pz]++;
    while(ci<nc && x+2>cps[ci]){ // counts for odd x <= cps[ci]
      if(x<=cps[ci] && x+2>cps[ci]){
        printf("N %llu",(unsigned long long)cps[ci]);
        for(int v=3;v<=MAXV;v+=2) if(cnt[v]) printf(" %d:%llu",v,(unsigned long long)cnt[v]);
        printf("\n"); fflush(stdout);
      }
      ci++;
    }
  }
  return 0;
}
