// Monte Carlo on the relation automaton (exact transitions in __int128; overflow = censored, counted unmerged).
// usage: mc m d sw N Kmax seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef __int128 i128;
static uint64_t s[2];
static inline uint64_t rnd(void){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static i128 pow3[80];
int main(int argc,char**argv){
  int m0=atoi(argv[1]); long long d0=atoll(argv[2]); int sw0=atoi(argv[3]); long N=atol(argv[4]); long K=atol(argv[5]);
  s[0]=0x9E3779B97F4A7C15ULL^strtoull(argv[6],0,10); s[1]=0xD1B54A32D192ED03ULL;
  pow3[0]=1; for(int i=1;i<80;i++) pow3[i]=pow3[i-1]*3;
  // checkpoints at powers of 2 and K
  long *hist=calloc(K+2,sizeof(long)); long cens=0; int maxm=0;
  i128 LIM=((i128)1)<<122;
  for(long it=0;it<N;it++){
    int m=m0,sw=sw0; i128 d=d0; uint64_t bits=0; int nb=0; long t; int done=0;
    for(t=1;t<=K;t++){
      if(!nb){bits=rnd();nb=64;}
      int yb=bits&1; bits>>=1; nb--;
      int dodd=(int)(d&1);
      int sb= sw? (yb^dodd):yb;
      if(!dodd){ if(!sb) d/=2; else d=(3*d+1-pow3[m])/2; }
      else{
        if(!sb){ m++; d=(3*d+1)/2; }
        else if(m>=1){ d=(d-pow3[m-1])/2; m--; }
        else { d=(1-3*d)/2; m=1; sw=1-sw; }
      }
      if(m==0){ if(sw){d=-d;sw=0;} if(d==0){hist[t]++;done=1;break;} }
      if(m>maxm) maxm=m;
      if(m>=76|| d>LIM || d<-LIM){cens++;done=1;break;}
    }
  }
  long cum=0; printf("N=%ld K=%ld censored=%ld maxm=%d\n",N,K,cens,maxm);
  long next=1;
  for(long t=1;t<=K;t++){ cum+=hist[t]; if(t==next||t==K){ double un=1.0-(double)cum/N; printf("k=%7ld merged=%.5f unmerged=%.5f unmerged*sqrt(k)=%.4f\n",t,(double)cum/N,un,un*__builtin_sqrt((double)t)); next*=2; } }
  return 0;
}
