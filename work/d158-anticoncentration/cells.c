/* Dingus158: date atoms of tau_1(x), x = 3t+2 (3x+1), conditioned on the top CB bits of t (aligned cells), for CB = 0..CBMAX.
   cc -O3 -o cells cells.c -lm ; ./cells k CBMAX
   Per CB: b = k-CB free low bits; over cells: median and max of max_s P(tau=s | cell), all rows and strict rows;
   comparison columns: central binomial atom of b fair bits, and the peak 1/sqrt(pi*b/d) of a rounded Gaussian of variance b/(2d)
   (the variance W (9) gives the index when d*q = b bits are free). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 U;
#define MAXT 768
static inline U st(U n){ return (n&1)?(3*n+1)/2:n/2; }
static int cmpd(const void*a,const void*b){double x=*(const double*)a,y=*(const double*)b;return (x>y)-(x<y);}
int main(int argc,char**argv){
  int k=atoi(argv[1]), CBM=atoi(argv[2]); size_t NC=(size_t)1<<CBM;
  uint32_t *h[2]; h[0]=calloc(NC*(MAXT+1),4); h[1]=calloc(NC*(MAXT+1),4);
  U M=((U)1)<<k; long long over=0;
  for(U t=M;t<2*M;t++){
    U x=3*t+2,y=9*t+8,v=x; int gap=1,ok=1,s=0;
    for(int i=0;i<k;i++){ gap+=(int)(y&1)-(int)(x&1); if(gap<=0){ok=0;break;} x=st(x); y=st(y); }
    while(v!=1){ v=st(v); s++; }
    if(s>MAXT){over++;continue;}
    size_t ce=(size_t)((t-M)>>(k-CBM));
    h[0][ce*(MAXT+1)+s]++; if(ok) h[1][ce*(MAXT+1)+s]++;
  }
  double sc=sqrt((double)k), dd=2-log2(3.0);
  printf("# k=%d 3x+1 arm x=3t+2 target 1; dates above %d: %lld rows (dropped)\n",k,MAXT,over);
  printf("# CB cells b | all: median max (x sqrt k: median max) | strict: median max (x sqrt k) | binom atom(b) | Gauss peak var b/(2d) | implied var/b (all, median)\n");
  for(int cb=CBM;cb>=0;cb-=1){
    if(cb!=CBM && cb%3!=2 && cb!=0) continue;
    size_t nc=(size_t)1<<cb, grp=NC/nc; double *a0=malloc(8*nc),*a1=malloc(8*nc); size_t n0=0,n1=0;
    uint32_t *acc0=malloc(4*(MAXT+1)),*acc1=malloc(4*(MAXT+1));
    for(size_t c=0;c<nc;c++){ for(int s=0;s<=MAXT;s++){acc0[s]=0;acc1[s]=0;}
      for(size_t g=0;g<grp;g++){ uint32_t *p0=h[0]+(c*grp+g)*(MAXT+1),*p1=h[1]+(c*grp+g)*(MAXT+1); for(int s=0;s<=MAXT;s++){acc0[s]+=p0[s];acc1[s]+=p1[s];} }
      long long t0=0,m0=0,t1=0,m1=0; for(int s=0;s<=MAXT;s++){ t0+=acc0[s]; if(acc0[s]>m0)m0=acc0[s]; t1+=acc1[s]; if(acc1[s]>m1)m1=acc1[s]; }
      if(t0>=256) a0[n0++]=m0/(double)t0; if(t1>=256) a1[n1++]=m1/(double)t1; }
    qsort(a0,n0,8,cmpd); qsort(a1,n1,8,cmpd);
    int b=k-cb; double binom=exp(lgamma(b+1.0)-lgamma(b/2+1.0)-lgamma(b-b/2+1.0)-b*log(2.0)), gp=1/sqrt(M_PI*b/dd);
    double med0=n0?a0[n0/2]:0, mx0=n0?a0[n0-1]:0, med1=n1?a1[n1/2]:0, mx1=n1?a1[n1-1]:0;
    printf("%2d %7zu %2d | %.4f %.4f (%.3f %.3f) | %.4f %.4f (%.3f %.3f) [%zu cells] | %.4f | %.4f | %.3f\n",cb,nc,b,med0,mx0,sc*med0,sc*mx0,med1,mx1,sc*med1,sc*mx1,n1,binom,gp,med0>0?1/(2*M_PI*med0*med0*b):0.0);
    free(a0);free(a1);free(acc0);free(acc1);
  }
  return 0;
}
