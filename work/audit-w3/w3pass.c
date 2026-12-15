// w3pass.c -- Dingus118 (audit of W (3); CONTROLS row 35 in W's own family). Our own code, exact integers.
// Same pairs as w3fam.c: (floor(x), floor(lam x)), lam = 3^(D+r)/4^r, x = n+1/4, n+3/4, n in [2^k, 2^k*4/3), world 3x+1.
// Label with cutoff L: the passage value P_L(y) = first iterate of y that is <= L. It satisfies P_L(Ty) = P_L(y)
// for y > L, so it is an exactly invariant (multi-valued) label with cutoff x0 = L.
// Output: total variation distance between the joint law of (P_L(X1), P_L(X2)) and the product of its marginals,
// the share of pairs with equal passage value, and the number of cells with product-expectation >= 50 that are empty.
// usage: w3pass k D L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
#define NL 6
static uint64_t P[NL];
static uint64_t mulshift(uint64_t m, int sh){
  uint64_t t[NL+1]; u128 c=0;
  for(int i=0;i<NL;i++){ c += (u128)P[i]*m; t[i]=(uint64_t)c; c>>=64; } t[NL]=(uint64_t)c;
  int w=sh/64, b=sh%64; uint64_t lo=t[w], hi=(w+1<=NL)?t[w+1]:0;
  for(int i=w+2;i<=NL;i++) if(t[i]){fprintf(stderr,"too big\n");exit(4);}
  if(b==0){ if(hi){exit(4);} return lo; }
  if(hi>>b){exit(4);}
  return (lo>>b) | (hi<<(64-b));
}
static inline uint32_t pass(uint64_t y, uint32_t L){ u128 v=y; while(v>L){ v=(v&1)?(3*v+1)/2:v/2; } return (uint32_t)v; }
int main(int argc,char**argv){
  int k=atoi(argv[1]), gap=atoi(argv[2]); uint32_t L=(uint32_t)atoi(argv[3]);
  double g=log2(3.0), d0=2-g, th=g/d0; int r=(int)floor(th*gap), a=gap+r;
  for(int i=0;i<NL;i++)P[i]=0; P[0]=1;
  for(int j=0;j<a;j++){ u128 c=0; for(int i=0;i<NL;i++){ c+=(u128)P[i]*3; P[i]=(uint64_t)c; c>>=64; } }
  uint64_t *tab=calloc((size_t)(L+1)*(L+1),8), *m1=calloc(L+1,8), *m2=calloc(L+1,8); uint64_t tot=0, eq=0;
  uint64_t lo=1ULL<<k, hi=lo+lo/3;
  for(uint64_t n=lo;n<hi;n++){ uint32_t p1=pass(n,L);
    for(int s=1;s<=3;s+=2){ uint32_t p2=pass(mulshift(4*n+s,2*r+2),L); tab[(size_t)p1*(L+1)+p2]++; m1[p1]++; m2[p2]++; tot++; eq+=(p1==p2); } }
  double tv=0, noise=0; long empty=0, cells=0, big=0; double eqprod=0;
  for(uint32_t v=1;v<=L;v++) for(uint32_t w=1;w<=L;w++){ double e=(double)m1[v]*m2[w]/tot; if(e==0) continue; cells++;
    double o=(double)tab[(size_t)v*(L+1)+w]; tv+=fabs(o-e); noise+=sqrt(e)*0.7979; if(v==w) eqprod+=e; if(e>=50){ big++; if(o==0) empty++; } }
  printf("k=%d D=%d L=%u n=k/d=%.1f sqrt(n)=%.2f samples=%llu: TV(joint, product)=%.4f (sampling floor %.4f); equal values %.4f (product %.4f); cells with expectation>=50: %ld, of them empty: %ld\n",
    k,gap,L,k/d0,sqrt(k/d0),(unsigned long long)tot,tv/(2*tot),noise/(2*tot),(double)eq/tot,eqprod/tot,big,empty);
  return 0;
}
