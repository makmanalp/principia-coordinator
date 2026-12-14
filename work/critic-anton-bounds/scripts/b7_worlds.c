// Part m-bc4cd8b98d16 item (4): U and P in the worlds 3x+5 and 3x-1 (label: reaches the cycle of 1). Dingus52.
// U: share of n<2^20 with a counted merger of (n,n+a) by time 40.  P: unordered disagreements of the label between
// x=81t+2 and 9x+c on octaves Y<=t<2Y, for the conjugate offset c=2d and for c=2; density of the label.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static long D;
static inline long T(long v){ return (v&1)?(3*v+D)/2:v/2; }
int main(){
  long ds[3]={1,5,-1};
  for(int wi=0;wi<3;wi++){ D=ds[wi]; long M=729L*(2L<<16)+64; unsigned char *lab=malloc(M+1);
    for(long n=0;n<=M;n++){ if(n==0){lab[n]=0;continue;} long v=n; int l; long st=0;
      while(1){ v=T(v); st++; if(v==n){ l=(n==1||(D==5&&(n==2||n==4))||(D==1&&n==2)); break;} if(v<n){l=lab[v];break;} if(st>100000){l=0;break;} } lab[n]=l; }
    long c1=0; for(long n=1;n<=(1L<<24);n++) c1+=lab[n];
    printf("world 3x%+ld: density of reach-1 on [1,2^24]: %.4f\n",D,(double)c1/(1L<<24));
    printf("  U: counted merger of (n,n+a) by time 40, share of n<2^20:");
    long as[5]={1,2,3,5,25};
    for(int ai=0;ai<5;ai++){ long a=as[ai],mg=0; for(long n=1;n<(1L<<20);n++){ long u=n,v=n+a; int h=0,ok=0;
        for(int i=0;i<40;i++){ if(u==v&&h==0){ok=1;break;} int pu=u&1,pv=v&1; u=T(u); v=T(v); h+=pu-pv; } mg+=ok; }
      printf(" a=%ld: %.4f",a,(double)mg/(1L<<20)); }
    printf("\n  P: unordered disagreement share between x=81t+2 and 9x+c, (share, share*sqrt(log2 Y)):\n");
    long cs[2]={2*D,2}; for(int ci=0;ci<2;ci++){ if(ci==1&&D==1) continue; printf("    c=%ld:",cs[ci]);
      for(int k=8;k<=16;k+=4){ long Y=1L<<k,c=0; for(long t=Y;t<2*Y;t++){ long x=81*t+2; c+=(lab[x]!=lab[9*x+cs[ci]]); } printf("  Y=2^%d: %.4f, %.4f",k,(double)c/Y,(double)c/Y*sqrt(k)); }
      printf("\n"); }
    double rho=(double)c1/(1L<<24); printf("  2*rho*(1-rho) = %.4f\n",2*rho*(1-rho)); free(lab); }
  return 0;
}
