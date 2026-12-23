// Orientation counts O_k = #{x in [2^k,2^(k+1)) : g(2x)=1, g(2x+1)=0} for labels g of the map
// T_d(n) = n/2 (n even), (3n+d)/2 (n odd).  Modes:
//   world d target t : g(n)=1 iff the orbit of n ends in the cycle whose least element is t
//   avoid u          : d=1, g(n)=1 iff the orbit of n never visits u  (surgery world g_u; g(u)=0)
//   hit a            : d=1, prints the fraction of n in [2^K,2^(K+1)) whose orbit visits a
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static long d; static unsigned char *g; static uint64_t NMAX;
static u128 T(u128 n){ return (n & 1) ? (3*n + (u128)(long)0 + (d>=0 ? (u128)d : 0) - (d<0 ? (u128)(-d) : 0)) / 2 : n/2; }
static uint64_t cycmin(uint64_t n){ u128 x=n; for(int i=0;i<200000;i++) x=T(x); u128 m=x,y=T(x); while(y!=x){ if(y<m) m=y; y=T(y);} return (uint64_t)m; }
int main(int argc,char**argv){
  const char*mode=argv[1]; int K=atoi(argv[2]); NMAX=(uint64_t)1<<(K+2); g=malloc(NMAX);
  uint64_t SMALL=1<<14;
  if(!strcmp(mode,"world")){ d=atol(argv[3]); uint64_t t=atoll(argv[4]);
    for(uint64_t n=1;n<SMALL;n++) g[n]=(cycmin(n)==t);
    for(uint64_t n=SMALL;n<NMAX;n++){ u128 x=n; while(x>=n) x=T(x); g[n]=g[(uint64_t)x]; }
  } else { d=1; uint64_t u=atoll(argv[3]); int hit=!strcmp(mode,"hit");
    for(uint64_t n=1;n<NMAX;n++){ u128 x=n; int v=0;            // v = orbit visits u
      if(n<=u || n<SMALL){ while(1){ if(x==u){v=1;break;} if(x==1) break; x=T(x);} }
      else { while(x>=n) x=T(x); v=!g[(uint64_t)x]; }
      g[n]=!v; }
    if(hit){ for(int k=K-4;k<=K+1;k+=1){ uint64_t c=0,lo=(uint64_t)1<<k; for(uint64_t n=lo;n<2*lo;n++) c+=!g[n]; printf("a=%llu k=%d dens=%.6g a*dens=%.4f\n",(unsigned long long)u,k,(double)c/lo,(double)u*c/lo);} return 0; }
  }
  printf("# k  O_k  O_k/2^k  O_k*sqrt(k)/2^k  rev/2^k  lambda(zeros in [2^(k+1),2^(k+2)))  O_k/(lam(1-lam)2^k)\n");
  for(int k=8;k<=K;k++){ uint64_t lo=(uint64_t)1<<k,o=0,r=0,z=0; for(uint64_t x=lo;x<2*lo;x++){ int a=g[2*x],b=g[2*x+1]; o+=(a&&!b); r+=(!a&&b); z+=(!a)+(!b);} double lam=(double)z/(2*lo);
    if(k%2==0||k==K) printf("%2d %10llu %.5f %.4f %.5f %.5f %.4f\n",k,(unsigned long long)o,(double)o/lo,(double)o*__builtin_sqrt(k)/lo,(double)r/lo,lam,lam>0&&lam<1?(double)o/lo/(lam*(1-lam)):0.0); }
  return 0; }
