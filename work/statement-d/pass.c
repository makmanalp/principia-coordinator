// pass.c -- Dingus116, part think-ab2aa0dd9f16. Own code, exact integers (unsigned __int128).
// World d in {1,-1,5}: T(n) = n/2 (n even), (3n+d)/2 (n odd).
// Pair x = 27t+d, y = 81t+2d (= T(54t+d)), t in [2^k, 2^(k+1)), exhaustive.
// h_i = -1 + #odd(x, before i) - #odd(y, before i);  Eminus = { h_i <= -1 for all i <= k }.
// Pass_L(n) = first iterate of n that is < L (lies in [L/2, L)).
// Output (binary, to file): mu[X] = #{t: Pass(x)=X}, nu[Y] = #{t: Pass(y)=Y}  (all t in the octave),
//   p[X][Y] = #{t in Eminus: Pass(x)=X, Pass(y)=Y},  and counts.
// usage: pass d k L outfile [all]   (with "all": p counts every t, not only Eminus)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int D;
static inline u128 step(u128 n){ return (n&1) ? (3*n + D)/2 : n/2; }
int main(int argc,char**argv){
  int allflag = argc>5; D=atoi(argv[1]); int k=atoi(argv[2]); uint32_t L=(uint32_t)atoi(argv[3]); uint32_t H=L/2;
  uint64_t *mu=calloc(H,8), *nu=calloc(H,8); uint32_t *p=calloc((size_t)H*H,4);
  uint64_t lo=1ULL<<k, nE=0, nMergedByK=0;
  for(uint64_t t=lo;t<2*lo;t++){
    u128 x=(u128)27*t+D, y=(u128)81*t+2*D; uint32_t X=0,Y=0; int h=-1, neg=1;
    for(int i=1;i<=k;i++){
      int px=(int)(x&1), py=(int)(y&1); x=step(x); y=step(y); h+=px-py; if(h>-1) neg=0;
      if(!X && x<L) X=(uint32_t)x; if(!Y && y<L) Y=(uint32_t)y;
    }
    while(!X){ if(x>>125){fprintf(stderr,"overflow\n");return 2;} x=step(x); if(x<L) X=(uint32_t)x; }
    while(!Y){ if(y>>125){fprintf(stderr,"overflow\n");return 2;} y=step(y); if(y<L) Y=(uint32_t)y; }
    if(X<H||Y<H){fprintf(stderr,"passage below L/2 at t=%llu\n",(unsigned long long)t);return 3;}
    mu[X-H]++; nu[Y-H]++;
    if(neg || allflag){ nE++; p[(size_t)(X-H)*H+(Y-H)]++; }
  }
  FILE*f=fopen(argv[4],"wb"); uint64_t hdr[4]={(uint64_t)k,L,lo,nE};
  fwrite(hdr,8,4,f); fwrite(mu,8,H,f); fwrite(nu,8,H,f); fwrite(p,4,(size_t)H*H,f); fclose(f);
  printf("d=%d k=%d L=%u octave=%llu Eminus=%llu (%.5f)\n",D,k,L,(unsigned long long)lo,(unsigned long long)nE,(double)nE/lo);
  return 0;
}
