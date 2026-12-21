/* Signed vs unsigned bin sums of e(n) = f(2n+1) - f(2n) on n in [2^k, 2^(k+1)).
   T_b = 2^-k sum over aligned bins of length 2^b of |sum e|, U = 2^-k sum |e| (estimated on NB random
   aligned blocks of length 2^bmax; 20 batches for standard errors of the ratio T_b/U).
   Labels: hit5 (3x+1: orbit visits 5), stay (3x+1: orbit never exceeds L = Lmult*2^k),
           m3 (3x-1 shortcut T(2v+1)=3v+1: orbit reaches 1, not the 5- or 17-cycle).
   Usage: lab label k bmax NB seed [Lmult]  */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128;
#define TB (1u<<24)
static uint8_t *ftab; static uint64_t *ptab; static int mode; static u128 Lcap;
static uint64_t rs; static uint64_t rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline u128 T(u128 v){ return (v&1) ? 3*(v>>1) + (mode==2?1:2) : v>>1; }
static void build(void){
  if (mode==1){ ptab=malloc(8ull*TB); ptab[0]=0; ptab[1]=2; ptab[2]=2;
    for(uint64_t m=3;m<TB;m++){ u128 v=m, mx=m; while(v>=m){ v=T(v); if(v>mx) mx=v; } uint64_t p=ptab[v]; if(p>mx) mx=p; ptab[m]=(uint64_t)mx; }
  } else { ftab=malloc(TB); memset(ftab,0,TB);
    if(mode==0){ ftab[1]=0; ftab[2]=0; ftab[3]=1; ftab[4]=0; ftab[5]=1;
      for(uint64_t m=6;m<TB;m++){ u128 v=T(m); while(v>=m) v=T(v); ftab[m]=ftab[v]; } }
    else { ftab[1]=1; ftab[2]=1;
      for(uint64_t m=3;m<TB;m++){ u128 v=T(m); long c=0; while(v>m){ v=T(v); if(++c>100000){fprintf(stderr,"cap %llu\n",(unsigned long long)m); exit(1);} }
        ftab[m] = (v==m) ? 0 : ftab[v]; } } }
}
static int f(u128 m){
  if (mode==1){ u128 v=m; if(v>Lcap) return 0; while(v>=TB){ v=T(v); if(v>Lcap) return 0; } return (u128)ptab[v] <= Lcap; }
  u128 v=m; while(v>=TB) v=T(v); return ftab[v];
}
int main(int argc,char**argv){
  const char*lab=argv[1]; int k=atoi(argv[2]); int bmax=atoi(argv[3]); long NB=atol(argv[4]); rs=strtoull(argv[5],0,10)*2654435761ULL+88172645463325252ULL;
  double Lm = argc>6 ? atof(argv[6]) : 96.0;
  mode = !strcmp(lab,"hit5")?0 : !strcmp(lab,"stay")?1 : 2;
  Lcap = (u128)ldexp(Lm,k);
  build();
  int nb=20; int exh = NB<=0; uint64_t X0=1ull<<k; if(exh){ NB=(long)((X0>>bmax)); nb=16; if(NB<nb) nb=(int)NB; } long per=NB/nb; int W=1<<bmax;
  int8_t *e=malloc(W);
  double Tb[nb][bmax+1], Ub[nb]; memset(Tb,0,sizeof Tb); memset(Ub,0,sizeof Ub);
  uint64_t X=1ull<<k; uint64_t nblocks = X>>bmax;
  for(int bt=0;bt<nb;bt++) for(long q=0;q<per;q++){
    uint64_t blk = exh ? (uint64_t)(bt*per+q) : rnd()%nblocks; uint64_t n0 = X + (blk<<bmax);
    long u=0; for(int i=0;i<W;i++){ u128 n=n0+i; e[i]=(int8_t)(f(2*n+1)-f(2*n)); u+=abs(e[i]); }
    Ub[bt]+=u;
    for(int b=0;b<=bmax;b++){ int w=1<<b; long s=0; for(int i=0;i<W;i+=w){ long t=0; for(int j=0;j<w;j++) t+=e[i+j]; s+=labs(t);} Tb[bt][b]+=s; }
  }
  double tot=(double)per*nb*W, Ut=0; for(int bt=0;bt<nb;bt++) Ut+=Ub[bt];
  printf("# lab=%s k=%d bmax=%d NB=%ld Lmult=%g  U=%.6f sqrt(k)U=%.5f\n",lab,k,bmax,per*nb,Lm,Ut/tot,sqrt(k)*Ut/tot);
  printf("# b  T_b/U  se  sqrt(k)*T_b\n");
  for(int b=0;b<=bmax;b++){ double Tt=0; for(int bt=0;bt<nb;bt++) Tt+=Tb[bt][b];
    double R=Tt/Ut, s2=0; for(int bt=0;bt<nb;bt++){ double rb = Ub[bt]>0? Tb[bt][b]/Ub[bt] : R; s2+=(rb-R)*(rb-R);} 
    printf("%d %.5f %.5f %.5f\n",b,R,sqrt(s2/(nb-1)/nb),sqrt(k)*Tt/tot); }
  return 0;
}
