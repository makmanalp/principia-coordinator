// nstar.c: for odd d coprime to 3, T_d(n)=n/2 or (3n+d)/2 on units gcd(n,d)=1.
// Prints d, refmin (minimum of the cycle entered by 1), n* = least unit whose cycle differs from that of 1
// (0 if none up to the cutoff), n* mod 4 class flag (1 if n* = d mod 4), cycle min of n*.
// Exact 64-bit integers with an overflow guard. usage: nstar dlo dhi cutoff
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static u64 d; static int ovf;
static inline u64 T(u64 x){ if(x&1){ if(x>(1ULL<<61)) ovf=1; return (3*x+d)>>1;} return x>>1; }
static u64 g(u64 a,u64 b){ while(b){u64 t=a%b;a=b;b=t;} return a; }
// returns cycle min of orbit of n, or 0 if orbit drops below 'floor' first (floor=0: never)
static u64 cyc(u64 n,u64 fl){
  u64 tort=n,x=n,pw=1,lam=0;
  for(;;){ x=T(x); lam++; if(x<fl) return 0; if(x==tort) break; if(lam==pw){tort=x;pw<<=1;lam=0;} }
  u64 m=x,y=T(x); while(y!=x){ if(y<m)m=y; y=T(y);} return m; }
int main(int c,char**v){ u64 dlo=atoll(v[1]),dhi=atoll(v[2]),cut=atoll(v[3]);
  for(d=dlo|1; d<=dhi; d+=2){ if(d%3==0) continue; ovf=0;
    u64 ref=cyc(1,0), ns=0, cm=0;
    for(u64 n=3;n<=cut;n+=2){ if(n>d && ((n-d)&3)==0) continue; if(g(n,d)!=1) continue;
      u64 m=cyc(n,n); if(m && m!=ref){ ns=n; cm=m; break; } }
    printf("%llu %llu %llu %d %llu %d\n",d,ref,ns,ns?(int)(((ns-d)&3)==0):0,cm,ovf); fflush(stdout); }
  return 0; }
