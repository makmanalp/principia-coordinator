// Dingus107: world 3x+d. usage: hit d kmax ncyc t1 t2 ... (first ncyc targets are cycle minima; mask bit i = orbit hits t_i)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; typedef int64_t i64;
int main(int argc,char**argv){
  int D=atoi(argv[1]), kmax=atoi(argv[2]), ncyc=atoi(argv[3]); int nt=argc-4; i64 tg[8]; for(int i=0;i<nt;i++) tg[i]=atoll(argv[4+i]);
  u64 TS=1ull<<28; uint8_t *tab=malloc(TS); uint8_t cm=(1<<ncyc)-1;
  u64 cnt[8]={0}, adj=0, X=1ull<<kmax; uint8_t prev=0; int nextk=12;
  for(u64 n=1;n<=X;n++){
    uint8_t m=0; i64 v=n;
    if(n<=2000){ for(int j=0;j<20000;j++){ for(int t=0;t<nt;t++) if(v==tg[t]) m|=1<<t; v=(v&1)?(3*v+D)/2:v/2; } }
    else { i64 lim=n<TS?(i64)n:(i64)TS; do{ v=(v&1)?(3*v+D)/2:v/2; if(v>(1ll<<61)){fprintf(stderr,"overflow %llu\n",(unsigned long long)n);exit(1);} }while(v>=lim); m=tab[v]; }
    if(n<TS) tab[n]=m;
    for(int t=0;t<nt;t++) cnt[t]+=m>>t&1;
    if(n>1 && ((m^prev)&cm)) adj++; prev=m;
    if(n==(1ull<<nextk)){ printf("X=2^%d adjdiff %.6f hits:",nextk,(double)adj/n); for(int t=0;t<nt;t++) printf(" %lld:%.6f",(long long)tg[t],(double)cnt[t]/n); printf("\n"); fflush(stdout); nextk+=2; }
  }
  return 0;
}
