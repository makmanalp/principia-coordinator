// erichou's masked escape sum (msg 9263361737544d21a599d92f941fc51b), pairs x=T^s(8n+5), y=T^s(8n+6).
// usage: masked b k R  -> prints sqrt(k)*mean S1 and sqrt(k)*mean S2.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 i128;
static i128 Tm(i128 v,int b){ return (v&1)? (3*v+b)/2 : v/2; }
typedef struct { i128 v; int idx; } P;
static int cmpP(const void*a,const void*b){ const P*x=a,*y=b; if(x->v<y->v) return -1; if(x->v>y->v) return 1; return x->idx-y->idx; }
static double lbinom_pmf(int n,int k){ // Pr(Bin(n,1/2)=k)
  if(k<0||k>n||n<0) return 0.0;
  return exp(lgamma(n+1.0)-lgamma(k+1.0)-lgamma(n-k+1.0)-n*log(2.0));
}
int main(int argc,char**argv){
  int b=atoi(argv[1]), k=atoi(argv[2]), R=atoi(argv[3]);
  double L3=log2(3.0), p=1.0/L3;
  double be=-p*log2(p)-(1-p)*log2(1-p);
  long H=(long)floor(pow((double)k,1.0/(2.0*be)));
  int t=(int)floor(2.0*k/(2.0-L3));
  int M=(int)ceil(R*sqrt((double)k));
  int i0=t+M, l=t+31*M, N=t+33*M, q=(N+2*M)/2;
  i128 *x=malloc(sizeof(i128)*(N+3)), *y=malloc(sizeof(i128)*(N+3));
  int *J=malloc(sizeof(int)*(N+4)); P *srt=malloc(sizeof(P)*(N+3));
  double S1=0,S2=0; long cnt=0;
  for(long n=1L<<k; n<(1L<<(k+1)); n++){
    x[0]=8*(i128)n+5; y[0]=8*(i128)n+6;
    for(int s=0;s<N+2;s++){ x[s+1]=Tm(x[s],b); y[s+1]=Tm(y[s],b); }
    J[0]=0; for(int s=0;s<N+2;s++) J[s+1]=J[s]+(int)(y[s]&1);
    // first repeat index of y: smallest s with y_s equal to some earlier y_j
    for(int s=0;s<N+2;s++){ srt[s].v=y[s]; srt[s].idx=s; }
    qsort(srt,N+2,sizeof(P),cmpP);
    int rep=N+5;
    for(int s=1;s<N+2;s++) if(srt[s].v==srt[s-1].v && srt[s].idx<rep) rep=srt[s].idx;
    i128 mx=0;
    for(int s=i0;s<i0;s++);
    // left mask: max(x_i..x_s) <= H, running
    mx=x[i0];
    for(int s=i0; s<=l-2; s+=2){
      if(s>i0){ if(x[s-1]>mx) mx=x[s-1]; if(x[s]>mx) mx=x[s]; }
      if(mx>H) break; // mask fails for this and all later s
      double w=lbinom_pmf(N-s-1, q-J[s]);
      if(w==0.0) continue;
      if(y[s]>H) S1+=w*(double)(J[s+2]-J[s]-1);
      else if(s<rep) S2+=w; // y_0..y_s all distinct iff s < first repeat index
    }
    cnt++;
  }
  printf("b=%+d k=%d R=%d H=%ld t=%d M=%d i=%d l=%d N=%d q=%d  S1=%.9f  S2=%.9f\n",
    b,k,R,H,t,M,i0,l,N,q, sqrt((double)k)*S1/cnt, sqrt((double)k)*S2/cnt);
  return 0;
}
