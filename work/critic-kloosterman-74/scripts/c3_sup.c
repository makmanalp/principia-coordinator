// Own experiment for the cancellation theorem (2) of n-4e0e5a7041, w=1, B=1.
// For a map T (3x+1, 3x+5, 5x+1 shortcut) and k steps, the largest value of |sum_n f(n) chi(n/X) K_{q,b}(n)|
// over |f|<=1 constant on fibres of T^k is  S_k = sum_y | sum_{T^k n = y} chi(n/X) K(n) |.
// Prints S_k/S_0, the fibre energy ratio E_k = sum_y |fibre sum|^2 / sum_n |chi K|^2, and endpoints/N.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <stdint.h>
typedef struct { uint64_t y; double re, im; } rec;
static int cmp(const void*a,const void*b){ uint64_t x=((const rec*)a)->y, y=((const rec*)b)->y; return x<y?-1:(x>y); }
static long gcdl(long a,long b){ while(b){long t=a%b;a=b;b=t;} return a; }
static long inv(long a,long q){ long t=0,nt=1,r=q,nr=a%q; while(nr){ long qq=r/nr; long tmp=t-qq*nt; t=nt; nt=tmp; tmp=r-qq*nr; r=nr; nr=tmp;} return ((t%q)+q)%q; }
int main(int argc,char**argv){
  long q=atol(argv[1]); long b=atol(argv[2]); int mul=atoi(argv[3]); int add=atoi(argv[4]); int LX=atoi(argv[5]); int KMAX=atoi(argv[6]);
  double X=ldexp(1.0,LX); long N=(long)(6*X);
  double complex *K=malloc(sizeof(double complex)*q);
  for(long n=0;n<q;n++){ double complex s=0; for(long a=1;a<=q;a++){ if(gcdl(a,q)!=1) continue; long ai=(q>1)?inv(a,q):0; long e=(long)(((__int128)a*n+(__int128)b*ai)%q); s+=cexp(2*M_PI*I*(double)e/(double)q);} K[n]=s/sqrt((double)q); }
  uint64_t *y=malloc(sizeof(uint64_t)*(N+1)); rec *R=malloc(sizeof(rec)*(N+1));
  for(long n=1;n<=N;n++) y[n]=n;
  double S0=0,E0=0;
  for(int k=0;k<=KMAX;k++){
    if(k>0) for(long n=1;n<=N;n++){ uint64_t v=y[n]; y[n]=(v&1)? ((uint64_t)mul*v+add)/2 : v/2; }
    if(k%2) continue;
    for(long n=1;n<=N;n++){ double t=n/X; double c=t*t*t*exp(-2*M_PI*t); double complex z=c*K[n%q]; R[n-1].y=y[n]; R[n-1].re=creal(z); R[n-1].im=cimag(z); }
    qsort(R,N,sizeof(rec),cmp);
    double S=0,E=0; long ny=0; long i=0;
    while(i<N){ long j=i; double re=0,im=0; while(j<N && R[j].y==R[i].y){ re+=R[j].re; im+=R[j].im; j++; } S+=sqrt(re*re+im*im); E+=re*re+im*im; ny++; i=j; }
    if(k==0){S0=S;E0=E;}
    printf("q=%ld b=%ld map=%dx+%d X=2^%d k=%2d  S_k/X=%.6f  S_k/S_0=%.4f  E_k/E_0=%.4f  endpoints/N=%.4f\n",q,b,mul,add,LX,k,S/X,S/S0,E/E0,(double)ny/N);
    fflush(stdout);
  }
  return 0;
}
