// Brute-force exact-clock rows (own code, Dingus109). World T(x)=x/2 (even), (m x+d)/2 (odd), d>0.
// Counts odd x>0 prime to m, x <= y*2^A/m^n, with T^A(x)=y and exactly n odd steps in steps 0..A-1.
// N_all: all such x.  N_first: additionally T^k(x)!=y for 0<=k<A.  A = round(c*n) with c=cnum/cden.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
int main(int argc,char**argv){
  u64 m=atoll(argv[1]),d=atoll(argv[2]),y=atoll(argv[3]); int n0=atoi(argv[4]),n1=atoi(argv[5]),step=atoi(argv[6]); int cnum=atoi(argv[7]),cden=atoi(argv[8]);
  printf("world %llux+%llu target y=%llu clock A=%d/%d n\n n   A      xmax   N_all N_first    mean=C(A-1,n-1)/m^n  N_all/mean N_first/mean  ln(N_all)/n  rate_mean\n",m,d,y,cnum,cden);
  for(int n=n0;n<=n1;n+=step){ int A=(cnum*n)/cden;
    long double xb=(long double)y*powl(2.0L,A)/powl((long double)m,n); u64 xmax=(u64)xb+1;
    u64 nall=0,nfirst=0;
    for(u64 x=1;x<=xmax;x+=2){ if(x%m==0)continue; u128 t=x; int odd=0,early=0,ok=1;
      for(int k=0;k<A;k++){ if(t==y&&k>0)early=1; if(t==y&&k==0)early=1; if(t&1){ if(++odd>n){ok=0;break;} t=(m*t+d)>>1; } else t>>=1; }
      if(ok&&odd==n&&t==y){ nall++; if(!early)nfirst++; } }
    long double lmean=lgammal(A)-lgammal(n)-lgammal(A-n+1)-n*logl((long double)m);
    long double mean=expl(lmean);
    printf("%2d %3d %10llu %7llu %7llu %14.2Lf %10.4Lf %10.4Lf %10.4f %10.4Lf\n",n,A,xmax,nall,nfirst,mean,nall/mean,nfirst/mean,nall?log((double)nall)/n:0.0,lmean/n); fflush(stdout);
  } return 0;}
