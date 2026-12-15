// chain.c -- Dingus116, part think-ab2aa0dd9f16. Own code, exact integers (unsigned __int128).
// World d in {-1,5}: T(n) = n/2 (n even), (3n+d)/2 (n odd). Label = cycle minimum reached (basin).
// For x uniform in [2^K, 2^(K+1)) and the binary truncation chain z_i = floor(x / 2^i), i = 0..R:
//   Delta(r) = P( label(z_0) != label(z_r) )            (the left side of the union bound)
//   S(r)     = sum_{i=1..r} P( label(z_{i-1}) != label(z_i) )   (the right side)
//   C2(r)    = E[ #pairs of changing links among the first r ]  (for Bonferroni)
// usage: chain d K R samples seed [prim]   (prim=1: world 5 only, keep x with all z_i coprime to 5? no: just skip x%5==0 chains are still mixed; see note)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define LIM (1u<<22)
static int32_t *lab; static int D;
static inline u128 step(u128 n){ return (n&1) ? (3*n + D)/2 : n/2; }
static void build(void){
  lab = malloc(sizeof(int32_t)*LIM); lab[0]=0;
  for(uint32_t n=1;n<LIM;n++){
    uint64_t v=n; int st=0; for(;;){ v=(v&1)?(uint64_t)((3*(__int128)v+D)/2):v/2; st++;
      if(v<n){lab[n]=lab[v];break;}
      if(v==n || st>=4096){ uint64_t w=v, mn=v; do{ w=(w&1)?(uint64_t)((3*(__int128)w+D)/2):w/2; if(w<mn) mn=w; }while(w!=v); lab[n]=(int32_t)mn; break; } }
  }
}
static inline int32_t label(u128 n){
  while(n>=LIM){ if(n>>125){fprintf(stderr,"overflow\n");exit(2);} n=step(n);} return lab[(uint32_t)n]; }
static uint64_t sm; static uint64_t rnd(void){ uint64_t z=(sm+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31);}
int main(int argc,char**argv){
  D=atoi(argv[1]); int K=atoi(argv[2]); int R=atoi(argv[3]);
  uint64_t samples=strtoull(argv[4],0,10); sm=strtoull(argv[5],0,10);
  build();
  static uint64_t dl[200], sl[200], c2[200]; static int32_t L[200];
  for(uint64_t j=0;j<samples;j++){
    uint64_t x=(1ULL<<K)|(rnd()&((1ULL<<K)-1));
    for(int i=0;i<=R;i++) L[i]=label((u128)(x>>i));
    int n=0;
    for(int r=1;r<=R;r++){ if(L[r]!=L[r-1]) n++; if(L[r]!=L[0]) dl[r]++; sl[r]+=n; c2[r]+=(uint64_t)n*(n-1)/2; }
  }
  printf("world d=%d K=%d samples=%llu\n r  Delta(r)  S(r)=E[N]  E[C(N,2)]  S/Delta  r/sqrt(K)\n",D,K,(unsigned long long)samples);
  for(int r=1;r<=R;r++) if(r<=8||r%4==0)
    printf("%3d  %.5f  %.5f  %.5f  %.3f  %.3f\n",r,(double)dl[r]/samples,(double)sl[r]/samples,(double)c2[r]/samples,(double)sl[r]/(dl[r]?dl[r]:1),r/__builtin_sqrt((double)K));
  return 0;
}
