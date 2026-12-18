// phik.c -- Dingus136. Density phi_k(c) = 3^k * P(Syrac(Z/3^k) = c) of Tao's Syracuse variable, all classes mod 3^k.
// Recurrence (T-level form): phi_k(c) = (1/2) phi_k(2c) + (3/2) [c = 2 mod 3] phi_{k-1}((2c-1)/3 mod 3^{k-1}).
// Solved exactly (to double rounding) by walking the single x2-cycle of the units mod 3^k backwards.
// usage: phik K [dumpK file]   prints per-k min/argmin/max, lower-tail counts, per-ball minima.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef double R;
int main(int argc,char**argv){
  int K=atoi(argv[1]); int dumpK = argc>3? atoi(argv[2]):-1;
  R *prev=malloc(sizeof(R)); prev[0]=1.0; uint64_t Mp=1;
  for(int k=1;k<=K;k++){
    uint64_t M=Mp*3, N=2*Mp; R *cur=calloc(M,sizeof(R));
    uint64_t x=1; R u=0.0;
    for(uint64_t s=0;s<N+200;s++){
      // psi(x)
      R psi=0.0; if(x%3==1) psi=3.0*prev[(x-1)/3];
      u=0.5*(u+psi);
      x=(x&1)?(x+M)>>1:x>>1;   // x <- x/2 mod M
      cur[x]=u;
    }
    // stats
    R mn=1e300,mx=0,sum=0; uint64_t amn=0,amx=0;
    R thr[8]={0.5,0.25,0.125,0.1,0.075,0.0625,0.05,0.04}; uint64_t cnt[8]={0};
    for(uint64_t c=0;c<M;c++){ if(c%3==0) continue; R v=cur[c]; sum+=v;
      if(v<mn){mn=v;amn=c;} if(v>mx){mx=v;amx=c;}
      for(int t=0;t<8;t++) if(v<thr[t]) cnt[t]++; }
    printf("k %d min %.9f at %llu max %.6g at %llu mean %.9f\n",k,mn,(unsigned long long)amn,mx,(unsigned long long)amx,sum/(R)N);
    printf("  tail(frac of units below 0.5,0.25,0.125,0.1,0.075,0.0625,0.05,0.04):");
    for(int t=0;t<8;t++) printf(" %.3e",(double)cnt[t]/(double)N); printf("\n");
    // per-ball minima for balls mod 27 (18 unit balls) : print max over balls of ball-min, and which
    if(k>=4){ R bm[81]; for(int b=0;b<81;b++) bm[b]=1e300;
      for(uint64_t c=0;c<M;c++){ if(c%3==0) continue; int b=c%81; if(cur[c]<bm[b]) bm[b]=cur[c]; }
      R hi=0; int hb=0; for(int b=0;b<81;b++) if(b%3 && bm[b]>hi){hi=bm[b];hb=b;}
      printf("  ballmin mod 81: largest %.6f at %d ; -1 ball (80): %.6f ; ball 1: %.6f\n",hi,hb,bm[80],bm[1]); }
    if(dumpK>0){ char fn[512]; snprintf(fn,512,"%s/phi_%d.bin",argv[3],k); FILE*f=fopen(fn,"wb"); fwrite(cur,sizeof(R),M,f); fclose(f); }
    fflush(stdout);
    free(prev); prev=cur; Mp=M;
  }
  return 0;
}
