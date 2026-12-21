/* Monte Carlo for H_t = 2^-t sum_{x mod 2^t} |1 + J_t(3x+r) - J_t(x)|, exact per sample:
   x uniform in [0, 2^tmax) (so x mod 2^s is uniform for every s <= tmax), multiword integers.
   Map T(2v)=v, T(2v+1)=3v+r (r=2: 3x+1; r=1: 3x-1). Merged pairs (equal values) freeze the gap.
   Usage: hmc r tmax M seed.  Prints, at s = 2^i and 1.5*2^i: mean |gap_s|, its s.e., unmerged fraction. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128;
static uint64_t rs;
static uint64_t rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }
typedef struct { uint64_t *w; int n; } big;
static void stepb(big *a, int r, int *odd){
  uint64_t *w=a->w; int n=a->n;
  if (w[0]&1){ *odd=1;  /* (3a + (2r-3))/2 : r=2 -> (3a+1)/2 ; r=1 -> (3a-1)/2 */
    u128 c = (r==2)?1:0; /* compute 3a + 1 or 3a - 1 */
    if (r==2){ for(int i=0;i<n;i++){ u128 v=(u128)w[i]*3+c; w[i]=(uint64_t)v; c=v>>64; } if(c){ w[n++]=(uint64_t)c; } }
    else { /* 3a - 1, a odd so 3a >= 3 */ u128 cc=0; for(int i=0;i<n;i++){ u128 v=(u128)w[i]*3+cc; w[i]=(uint64_t)v; cc=v>>64; } if(cc){ w[n++]=(uint64_t)cc; }
      int i=0; while(w[i]==0){ w[i]=~0ULL; i++; } w[i]--; }
  } else *odd=0;
  for(int i=0;i<n-1;i++) w[i]=(w[i]>>1)|(w[i+1]<<63);
  w[n-1]>>=1; while(n>1 && w[n-1]==0) n--; a->n=n;
}
static int eqb(big *a, big *b){ return a->n==b->n && memcmp(a->w,b->w,8*a->n)==0; }
int main(int argc,char**argv){
  int r=atoi(argv[1]); int tmax=atoi(argv[2]); long M=atol(argv[3]); rs=strtoull(argv[4],0,10)*2654435761ULL+88172645463325252ULL;
  int L = tmax/64 + 8; L = L*2 + 8;
  int nck=0; int ck[128];
  for(int s=4; s<=tmax; s*=2){ ck[nck++]=s; if (s+s/2<=tmax && s>=4) ck[nck++]=s+s/2; }
  double *S1=calloc(nck,8),*S2=calloc(nck,8),*AL=calloc(nck,8),*Z0=calloc(nck,8);
  big x,y; x.w=calloc(L,8); y.w=calloc(L,8);
  for(long m=0;m<M;m++){
    int nl=(tmax+63)/64; for(int i=0;i<nl;i++) x.w[i]=rnd(); if(tmax%64) x.w[nl-1]&=(~0ULL)>>(64-tmax%64);
    x.n=nl; while(x.n>1&&x.w[x.n-1]==0) x.n--;
    /* y = 3x + r */
    { u128 c=r; for(int i=0;i<x.n;i++){ u128 v=(u128)x.w[i]*3+c; y.w[i]=(uint64_t)v; c=v>>64; } y.n=x.n; if(c) y.w[y.n++]=(uint64_t)c; }
    int gap=1, merged=0, ci=0;
    for(int s=1;s<=tmax;s++){
      if(!merged){ int ox,oy; stepb(&x,r,&ox); stepb(&y,r,&oy); gap+=oy-ox; if(x.w[0]==y.w[0] && eqb(&x,&y)) merged=1; }
      if(ci<nck && s==ck[ci]){ double a=abs(gap); S1[ci]+=a; S2[ci]+=a*a; AL[ci]+=!merged; Z0[ci]+=(!merged && gap==0); ci++; if(merged){ for(;ci<nck;ci++){S1[ci]+=a;S2[ci]+=a*a;} break; } }
    }
  }
  printf("# hmc r=%d tmax=%d M=%ld\n# s mean|gap| se unmerged_frac P(gap=0,unmerged)\n",r,tmax,M);
  for(int i=0;i<nck;i++){ double mu=S1[i]/M, v=S2[i]/M-mu*mu; printf("%d %.5f %.5f %.5f %.5f\n",ck[i],mu,sqrt(v/M),AL[i]/M,Z0[i]/M); }
  return 0;
}
