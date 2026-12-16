// Sorbet118: L_n = (V_n - V_{n+1})/E_n control engine for anton n-2238b73694.
// Derived from work/anton-vn/fast.c (Sorbet117). usage: ln q lgN NMAX [cap]
// odd x in [3,N], p_0=1/x, R_q(y)=(3y+q*2^v)/4, drop half-integers and powers of two (every world).
// Output per n and dyadic bucket b (y in [2^b,2^{b+1})): n b E_b V_b Ea_b Va_b  (a = alive/non-terminating sites, fl==2)
// plus line "M n mass massalive esc". Head sums over y<=T=2^k are EXACT (no ancestor beyond N) when 2^k <= Y_{n+1}, Y_n=floor(N*c^n), c=3/4 (q>=0), 7/10 (q<0, see table.py).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long double ld;
static long Q;
static inline int pw2(uint64_t y){return (y&(y-1))==0;}
static inline int Rq(uint64_t y,uint64_t*out){
  uint64_t v=y&(~y+1); uint64_t z= Q>=0? 3*y+(uint64_t)Q*v : 3*y-(uint64_t)(-Q)*v;
  if(z&3) return 0; *out=z>>2; return 1;
}
int main(int argc,char**argv){
  Q=atol(argv[1]); int lg=atoi(argv[2]); int NMAX=atoi(argv[3]); int cap=argc>4?atoi(argv[4]):1000;
  uint64_t N=1ULL<<lg;
  double *a=calloc(N+1,sizeof(double)),*b=calloc(N+1,sizeof(double));
  uint8_t *fl=calloc(N+1,1);
  if(!a||!b||!fl){fprintf(stderr,"oom\n");return 1;}
  for(uint64_t y=1;y<=N;y++){
    uint64_t c=y; int res=2;
    for(int s=0;s<cap;s++){
      uint64_t nx;
      if(!Rq(c,&nx)){res=1;break;}
      if(pw2(nx)){res=1;break;}
      if(nx<y){res=fl[nx];break;}
      if(nx==y){res=2;break;}
      if(nx>((uint64_t)1<<60)){res=2;break;}
      c=nx;
    }
    if(pw2(y)) res=1;
    fl[y]=res;
  }
  for(uint64_t x=3;x<=N;x+=2) a[x]=1.0/(double)x;
  double escmass=0;
  for(int n=0;n<=NMAX;n++){
    ld E[64]={0},V[64]={0},Ea[64]={0},Va[64]={0}; ld M=0,Ma=0;
    for(uint64_t y=1;y<=N;y++){ double p=a[y]; if(p==0) continue;
      int h=__builtin_ctzll(y); int bk=63-__builtin_clzll(y); ld w=(ld)(h+2)*(h+2); ld p2=(ld)p*p;
      E[bk]+=p2; V[bk]+=w*p2; M+=p;
      if(fl[y]==2){Ea[bk]+=p2;Va[bk]+=w*p2;Ma+=p;}
    }
    printf("M %d %.18Le %.18Le %.6e\n",n,M,Ma,escmass);
    for(int bk=0;bk<=lg;bk++) printf("%d %d %.18Le %.18Le %.18Le %.18Le\n",n,bk,E[bk],V[bk],Ea[bk],Va[bk]);
    fflush(stdout);
    for(uint64_t y=1;y<=N;y++) b[y]=0;
    for(uint64_t x=1;x<=N;x++){ double p=a[x]; if(p==0) continue; uint64_t nx;
      if(!Rq(x,&nx)) continue; if(pw2(nx)) continue;
      if(nx>N){escmass+=p;continue;}
      b[nx]+=p; }
    double*t=a;a=b;b=t;
  }
  return 0;
}
