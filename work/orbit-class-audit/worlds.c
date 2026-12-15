// own: class sizes in T_d(n)=n/2 or (3n+d)/2 on positive n; class id = minimum of the cycle reached. counts n<=N with gcd(n,6)=1
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){ long d=atol(argv[1]); int K=atoi(argv[2]); uint64_t N=1ULL<<K;
  uint32_t*cl=calloc(N+1,4); uint64_t ids[64]; uint64_t cnt[64]={0},prev[64]={0}; int nid=0;
  for(uint64_t n=1;n<=N;n++){ uint64_t x=n,y=n; uint32_t c=0;
    #define STEP(v) ((v&1)?(uint64_t)((3*(__int128)v+d)/2):v/2)
    while(1){ x=STEP(x); if(x<n){c=cl[x];break;} y=STEP(y); y=STEP(y);
      if(x==y){ uint64_t mn=x,z=STEP(x); while(z!=x){ if(z<mn)mn=z; z=STEP(z);} c=(uint32_t)mn; int f=0; for(int i=0;i<nid;i++) if(ids[i]==mn) f=1; if(!f) ids[nid++]=mn; break; } }
    cl[n]=c;
    if(n%2&&n%3){ for(int i=0;i<nid;i++) if(ids[i]==c){cnt[i]++;break;} }
    if((n&(n-1))==0 && n>=(1ULL<<12) && ((63-__builtin_clzll(n))%4==0)){ int k=63-__builtin_clzll(n); printf("N=2^%d:",k);
      for(int i=0;i<nid;i++){ printf("  [%llu] %llu",ids[i],cnt[i]); if(prev[i]) printf(" (e=%.3f)",__builtin_log2((double)cnt[i]/prev[i])/4); prev[i]=cnt[i]; } printf("\n"); }
  } return 0; }
