/* Optimized twin of ref.py (same definitions); cross-checked against ref.py for k<=8.
   usage: fast p c toy k   toy: 0 const1, 1 y=1mod4, 2 constant-on-grid control (b==1 everywhere),
   3 true product in 5x+1 (needs p=5,c=1)  */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
static double bint5(uint64_t y){ /* true escape product in 5x+1, y odd */
  double prod=1.0; u128 x=y;
  for(int it=0; it<20000; it++){
    if(x==1||x==3||x==13||x==33||x==83||x==17||x==43||x==27) return 0.0;
    if(x > ((u128)1<<100)) return prod;
    u128 s=5*x+1; prod *= (double)(5*x)/(double)s;
    while((s&1)==0) s>>=1; x=s;
  }
  return 0.0;
}
static double *memo; static uint64_t MEMO=1u<<22;
static double bint(int toy, uint64_t y){
  if(toy==0||toy==2) return 1.0;
  if(toy==1) return (y%4==1)?1.0:0.0;
  if(y<MEMO){ if(memo[y]<0) memo[y]=bint5(y); return memo[y]; }
  return bint5(y);
}
int main(int argc,char**argv){
  int p=atoi(argv[1]), c=atoi(argv[2]), toy=atoi(argv[3]), k=atoi(argv[4]);
  memo=malloc(sizeof(double)*MEMO); for(uint64_t i=0;i<MEMO;i++) memo[i]=-1;
  uint64_t pw[40]; pw[0]=1; for(int i=1;i<40;i++) pw[i]=pw[i-1]*p;
  uint64_t lo=1ull<<(2*k);
  long double tot=0, bk=0;
  for(uint64_t m=lo+1; m<=2*lo; m+=2){
    double b;
    if(toy==2) b=1.0; else {
      uint64_t n=m; int j=k; double prod=1.0;
      for(;;){
        while(j>0 && n%p==0){ n/=p; j--; }
        if(j==0){ prod*=bint(toy,n); break; }
        uint64_t s=n+(uint64_t)c*pw[j-1];
        prod*=(double)n/(double)s;
        s>>=__builtin_ctzll(s); n=s; j--;
      }
      b=prod;
    }
    long double v=(long double)b/(long double)m;
    bk+=v; if(m%p==0) tot+=(p-1)*v; else tot-=v;
  }
  printf("p=%d c=%d toy=%d k=%d sqrtk_ck=%.7Lf ck=%.9Le Bk=%.7Lf\n",p,c,toy,k,sqrtl((long double)k)*tot,tot,bk);
  return 0;
}
