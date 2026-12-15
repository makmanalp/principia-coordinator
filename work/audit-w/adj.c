// adj.c -- Dingus114. Adjacent disagreement of an invariant label in the worlds T_d(y)=y/2 | (3y+d)/2.
// label: d=1: "visits 5" (invariant above 5); d=-1, d=5: "reaches the cycle of 1". Exact, all n in [X,2X), X=2^k.
// usage: adj d k
#include <stdio.h>
#include <stdlib.h>
typedef __int128 I;
static unsigned char *lab;
static long long cycmin(long long n,int d){ I y=n; for(int i=0;i<20000;i++) y=(y&1)?(3*y+d)/2:y/2;
  I m=y, z=y; for(int i=0;i<20000;i++){ z=(z&1)?(3*z+d)/2:z/2; if(z<m)m=z; } return (long long)m; }
int main(int argc,char**argv){
  int d=atoi(argv[1]); int k=atoi(argv[2]); long long X=1LL<<k; long long M=(d==5?10*X+12:2*X+2);
  lab=malloc(M+1); long long base=2000;
  for(long long n=1;n<=base;n++){ if(d==1){ I y=n; int v=0; for(int i=0;i<5000;i++){ if(y==5){v=1;break;} if(y==1)break; y=(y&1)?(3*y+1)/2:y/2; } lab[n]=v; }
    else lab[n]=(cycmin(n,d)==1); }
  for(long long n=base+1;n<=M;n++){ I y=n; while(y>=n) y=(y&1)?(3*y+d)/2:y/2; lab[n]=lab[(long long)y]; }
  long long c1=0,rho=0,c5=0,c55=0;
  for(long long n=X;n<2*X;n++){ rho+=lab[n]; c1+=(lab[n]!=lab[n+1]); if(d==5){ c5+=(lab[5*n]!=lab[5*n+1]); c55+=(lab[5*n]!=lab[5*n+5]); } }
  printf("world 3x%+d  X=2^%d  density=%.4f  adjacent (n,n+1) disagreement=%.4f",d,k,(double)rho/X,(double)c1/X);
  if(d==5) printf("  (5n,5n+1)=%.4f  (5n,5n+5)=%.4f",(double)c5/X,(double)c55/X);
  printf("\n"); return 0;
}
