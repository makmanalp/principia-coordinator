/* Leading-digit census at the left arm's first arrival at 1 (Pandoro220).
   Written from the statement of n-b6a4fcb3a1 (not from the author's code).
   World: T(u)=u/2 (u even), (3u+d)/2 (u odd), d in {1,-1,5,...}; positive integers only.
   usage: census d kmin kmax deadline_factor [mutant]
     deadline_factor 0 = no deadline (cap 4000 steps, early stop on a known non-1 cycle)
     optional 6th arg r: only x == r mod 8 (the (8t+5, 8t+6) columns use r=5).
     mutant: 0 none; 1 = test prefix "11" instead of "12"; 2 = read Z one step late (T^{tau+1}(x+1));
             3 = read Z one step early (T^{tau-1}(x+1)).
   Per octave 2^k <= x < 2^(k+1) (x>=3) prints: hits, Z>2, D (Z>1 lead 1), K(10), J(110,111,112,120),
   P12 (prefix 12, or 11 for mutant 1), P12 with no repeat, mantissa in [3/2,2) & Z>2 (A), and sqrt(k)/2^k scalings. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
static int d;
static uint64_t T(uint64_t u){ return (u&1)? (uint64_t)(((int64_t)(3*u)+d)/2) : u>>1; }
static uint64_t cyc[64]; static int ncyc=0;
static int oncyc(uint64_t v){ for(int i=0;i<ncyc;i++) if(cyc[i]==v) return 1; return 0; }
static void addcycle(uint64_t m){ uint64_t v=m; do{ cyc[ncyc++]=v; v=T(v);}while(v!=m); }
/* base-3 digits of z, most significant first; returns count */
static int digits3(uint64_t z, int *dg){ int t[50],n=0; while(z){t[n++]=z%3; z/=3;} for(int i=0;i<n;i++) dg[i]=t[n-1-i]; return n; }
int main(int argc,char**argv){
  d=atoi(argv[1]); int kmin=atoi(argv[2]), kmax=atoi(argv[3]); int df=atoi(argv[4]); int mut=argc>5?atoi(argv[5]):0; int res8=argc>6?atoi(argv[6]):-1; /* optional: only x == res8 mod 8 */
  if(d==5){ addcycle(5); addcycle(19); addcycle(23); addcycle(187); addcycle(347);} 
  if(d==-1){ addcycle(5); addcycle(17);} 
  static uint64_t ytraj[5000];
  long long first_nr=-1, first_p12=-1;
  printf("# d=%d deadline=%dk mutant=%d\n",d,df,mut);
  printf("# k hits Zgt2 D K J P12 P12norep A  sk*hits sk*D sk*P12 sk*(K-J) sk*(D-K+J)\n");
  for(int k=kmin;k<=kmax;k++){
    long long hits=0,zg2=0,D=0,K=0,J=0,P12=0,P12nr=0,A=0,P12off=0;
    uint64_t lo=1ULL<<k, hi=1ULL<<(k+1); if(lo<3) lo=3;
    int cap = df? df*k : 4000;
    for(uint64_t x=lo;x<hi;x++){
      if(res8>=0 && (x&7)!=(uint64_t)res8) continue;
      uint64_t u=x; int tau=-1;
      for(int s=0;s<cap;s++){ if(u==1){tau=s;break;} if(!df && ncyc && (s&7)==0 && oncyc(u)) break; u=T(u);} 
      if(tau<0 && u==1) tau=cap;
      if(tau<0) continue;
      hits++;
      int rt = tau + (mut==2) - (mut==3); if(rt<0) rt=0;
      uint64_t y=x+1; for(int s=0;s<rt;s++){ ytraj[s]=y; y=T(y);} uint64_t Z=y;
      int rep=0; for(int s=0;s<rt;s++) if(ytraj[s]==Z){rep=1;break;}
      if(Z>2) zg2++;
      int dg[50]; int n=digits3(Z,dg);
      if(Z>1 && dg[0]==1) D++;
      if(n>=2 && dg[0]==1 && dg[1]==0) K++;
      if(n>=3 && dg[0]==1 && dg[1]==1) J++; else if(n>=3 && dg[0]==1 && dg[1]==2 && dg[2]==0) J++;
      int want = (mut==1)?1:2;
      if(n>=2 && dg[0]==1 && dg[1]==want){ P12++; if(!oncyc(Z)) P12off++; if(!rep){ P12nr++; if(first_nr<0) first_nr=x;} if(first_p12<0) first_p12=x; }
      if(Z>2){ /* mantissa >= 3/2 : 2Z >= 3^(n) ... mantissa = Z/3^(n-1) in [3/2,2) iff 2Z >= 3^n and 3Z < 2*3^n */
        u128 p=1; for(int i=0;i<n;i++) p*=3; if((u128)2*Z>=p && (u128)3*Z<(u128)2*p) A++; }
    }
    double sk=sqrt((double)k)/pow(2.0,k);
    printf("%d %lld %lld %lld %lld %lld %lld %lld %lld off=%lld  %.4f %.5f %.5f %.5f %.5f\n",k,hits,zg2,D,K,J,P12,P12nr,A,P12off,
      sk*hits,sk*D,sk*P12,sk*(K-J),sk*(D-K+J));
    fflush(stdout);
  }
  printf("# first x with prefix (mutant-adjusted) and NO repeat: %lld ; first with prefix at all: %lld\n",first_nr,first_p12);
  return 0;
}
