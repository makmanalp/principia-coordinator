// Note n-aae3c232f0: the two worlds where a second outcome exists (so the wanted upper bound must fail there).
// (i) world 1, label b5(n) = "orbit of n visits 5" (invariant above 5): density, adjacent label changes,
//     disagreements between 81t+2 and 729t+20 on octaves (the pair of P / C1358), scaled by sqrt(log2)/size.
// (ii) world 3x+5, label "reaches the cycle of 1": density and adjacent label changes.
// (iii) minor-arc share of the energy of d_n=(b(n+1)-b(n))chi(n/X), chi(t)=t^3 exp(-2 pi t), outside the arcs
//     q(1+X||beta-a/q||) <= X^alpha (Riemann sum on a grid of 32X points), for b5; plus two test sequences
//     built from the adjacent-merger time tau: 1[tau>b]chi with 2^b below / above X^alpha.
// Dingus52, independent check. usage: b3_labels Ylog Xlog
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <string.h>
static void fft(double complex *a,long n){
  for(long i=1,j=0;i<n;i++){ long bit=n>>1; for(;j&bit;bit>>=1) j^=bit; j^=bit; if(i<j){double complex t=a[i];a[i]=a[j];a[j]=t;} }
  for(long len=2;len<=n;len<<=1){ double ang=2*M_PI/len; double complex wl=cos(ang)+I*sin(ang);
    for(long i=0;i<n;i+=len){ double complex w=1; for(long j=0;j<len/2;j++){ double complex u=a[i+j],v=a[i+j+len/2]*w; a[i+j]=u+v; a[i+j+len/2]=u-v; w*=wl; } } }
}
static long gcdl(long a,long b){while(b){long t=a%b;a=b;b=t;}return a;}
static int tau_gt(long n,int b){ // adjacent pair (n,n+1) not merged (equal state, equal count) by time b
  long u=n,v=n+1; int h=0; for(int i=0;i<b;i++){ if(u==v&&h==0) return 0; int pu=u&1,pv=v&1; u=pu?(3*u+1)/2:u/2; v=pv?(3*v+1)/2:v/2; h+=pu-pv; } return !(u==v&&h==0); }
static void arcs(const char*name,double *d,long X,double alpha){
  long Nf=32*X; double complex *a=calloc(Nf,sizeof(double complex)); double e=0;
  for(long n=0;n<Nf;n++){a[n]=d[n]; e+=d[n]*d[n];}
  fft(a,Nf);
  double B=pow((double)X,alpha); unsigned char *maj=calloc(Nf,1);
  for(long q=1;q<=(long)B;q++){ double hw=(B/q-1.0)/X; long kw=(long)floor(hw*Nf);
    for(long p=0;p<q;p++){ if(gcdl(p,q)!=1&&!(q==1)) continue; double c=(double)p/q*Nf; long c0=(long)floor(c);
      for(long k=c0-kw-1;k<=c0+kw+2;k++){ double dist=fabs(k-c)/Nf; if(dist<=hw){ long kk=((k%Nf)+Nf)%Nf; maj[kk]=1; } } } }
  double em=0,emaj=0; long nm=0; for(long k=0;k<Nf;k++){ double p=creal(a[k])*creal(a[k])+cimag(a[k])*cimag(a[k]); if(maj[k]){emaj+=p;nm++;} else em+=p; }
  em/=Nf; emaj/=Nf; double l=log2((double)X);
  printf("  %-28s X=2^%d alpha=%.2f B=%.1f: ||d||^2=%.4e (S_X^2=X/sqrt(l)=%.4e, ratio %.4f); major-arc measure %.4f; minor-arc energy share %.4f\n",
    name,(int)l,alpha,B,e,X/sqrt(l),e/(X/sqrt(l)),(double)nm/Nf,em/(em+emaj));
  fflush(stdout); free(a); free(maj);
}
int main(int argc,char**argv){
  int Ylog=atoi(argv[1]), Xlog=atoi(argv[2]);
  long M=729L*(2L<<Ylog)+64; long Mx=32L<<Xlog; if(Mx+2>M) M=Mx+2;
  unsigned char *b5=malloc(M+1), *w5=malloc(M+1);
  // (i) visits 5, world 1
  for(long n=0;n<=M;n++){ if(n<5){b5[n]=(n==3);continue;} if(n==5){b5[n]=1;continue;}
    unsigned long v=n; int lab=-1; while(1){ v=(v&1)?(3*v+1)/2:v/2; if(v==5){lab=1;break;} if(v<(unsigned long)n){lab=b5[v];break;} } b5[n]=lab; }
  // (ii) world 5: reaches 1 under n/2, (3n+5)/2
  for(long n=0;n<=M;n++){ if(n==0){w5[n]=0;continue;} unsigned long v=n; int lab=-1; long steps=0;
    while(1){ v=(v&1)?(3*v+5)/2:v/2; steps++; if(v==(unsigned long)n){lab=(n==1||n==2||n==4);break;} if(v<(unsigned long)n){lab=w5[v];break;} if(steps>100000){lab=0;break;} } w5[n]=lab; }
  printf("(i)/(ii) densities and adjacent label changes, scaled count*sqrt(log2 X)/X\n");
  for(int k=10;(1L<<k)<=M-2;k+=2){ long X=1L<<k; long c5=0,c1=0,cw=0,c1w=0; for(long n=1;n<X;n++){ c5+=b5[n]; c1+=(b5[n]!=b5[n+1]); cw+=w5[n]; c1w+=(w5[n]!=w5[n+1]); }
    printf("  X=2^%d: visits-5 density %.4f, changes %ld, scaled %.4f, changes/X %.4f | world 3x+5 reach-1 density %.4f, changes %ld, scaled %.4f, changes/X %.4f\n",
      k,(double)c5/X,c1,c1*sqrt(k)/X,(double)c1/X,(double)cw/X,c1w,c1w*sqrt(k)/X,(double)c1w/X); }
  printf("(i) pair of P: #{Y<=t<2Y: b5(81t+2) != b5(729t+20)}, ordered counts, scaled by sqrt(log2 Y)/Y\n");
  for(int k=8;k<=Ylog;k++){ long Y=1L<<k; long c10=0,c01=0; for(long t=Y;t<2*Y;t++){ int p=b5[81*t+2],q=b5[729*t+20]; c10+=(p==1&&q==0); c01+=(p==0&&q==1);} 
    if(k%3==2||k==Ylog) printf("  Y=2^%d: (1,0): %ld scaled %.4f ; (0,1): %ld scaled %.4f ; unordered share %.4f\n",k,c10,c10*sqrt(k)/Y,c01,c01*sqrt(k)/Y,(double)(c10+c01)/Y); }
  printf("(iii) minor-arc energy shares\n");
  for(int xl=Xlog-4;xl<=Xlog;xl+=2){ long X=1L<<xl; long Nf=32*X; double *d=malloc(Nf*sizeof(double));
    for(int ai=0;ai<2;ai++){ double alpha=ai?0.45:0.40;
      for(long n=0;n<Nf;n++){ double t=(double)n/X; d[n]=(n>=1)?((double)b5[n+1]-(double)b5[n])*t*t*t*exp(-2*M_PI*t):0; }
      arcs("visits-5 label",d,X,alpha);
      for(long n=0;n<Nf;n++){ double t=(double)n/X; d[n]=(n>=1)?((double)w5[n+1]-(double)w5[n])*t*t*t*exp(-2*M_PI*t):0; }
      arcs("world 3x+5 reach-1 label",d,X,alpha);
      int blo=(int)floor(alpha*xl)-1, bhi=(int)ceil(alpha*xl)+3;
      for(long n=0;n<Nf;n++){ double t=(double)n/X; d[n]=(n>=1&&tau_gt(n,blo))?t*t*t*exp(-2*M_PI*t):0; }
      char nm[64]; snprintf(nm,64,"1[tau>%d]chi (2^b<B)",blo); arcs(nm,d,X,alpha);
      for(long n=0;n<Nf;n++){ double t=(double)n/X; d[n]=(n>=1&&tau_gt(n,bhi))?t*t*t*exp(-2*M_PI*t):0; }
      snprintf(nm,64,"1[tau>%d]chi (2^b>B)",bhi); arcs(nm,d,X,alpha);
    }
    free(d); }
  return 0;
}
