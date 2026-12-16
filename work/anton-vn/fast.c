// Sorbet117: fast engine for anton's inequality V_n - V_{n+1} >= E_n (n-05a35c1522).
// usage: fast q lgN NMAX [cap]   q in {1,5,-1};  odd x in [3,N], p_0=1/x, R_q(y)=(3y+q*2^v)/4,
// drop half-integers and powers of two; ascending-order forward push; sites > N dropped (counted as 'esc').
// cols: n Y M E V Eh Vh Mn En Vn Ehn Vhn cnt cntn esc Es Vs Esn Vsn (s = shell Y/2<y<=Y, used by the heuristic tail)
// For each n: lines  n Y_n mass | E V (all sites) | Eh Vh (sites<=Y_n, exact: no ancestor beyond N) | same for "alive" (non-terminating within cap) mass
// Memory: 2 arrays of (N+1) doubles + 1 byte/site flags  (N=2^25 -> ~570MB).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long double ld;
static long Q;
static inline int pw2(uint64_t y){return (y&(y-1))==0;}
// returns 0 if half-integer, else new value in *out
static inline int Rq(uint64_t y,uint64_t*out){
  uint64_t v=y&(~y+1); uint64_t z= Q>=0? 3*y+(uint64_t)Q*v : 3*y-(uint64_t)(-Q)*v;
  if(z&3) return 0; *out=z>>2; return 1;
}
int main(int argc,char**argv){
  Q=atol(argv[1]); int lg=atoi(argv[2]); int NMAX=atoi(argv[3]); int cap=argc>4?atoi(argv[4]):1000;
  uint64_t N=1ULL<<lg;
  double *a=calloc(N+1,sizeof(double)),*b=calloc(N+1,sizeof(double));
  uint8_t *fl=calloc(N+1,1); // 1=terminates (power of two / half-integer within cap), 2=alive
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
  // head threshold Y_n = floor(N*c^n): c=3/4 (q>=0), 2/3 (q<0)
  uint64_t Y=N; double escmass=0;
  for(int n=0;n<=NMAX;n++){
    ld Es=0,Vs=0,Esn=0,Vsn=0,E=0,V=0,Eh=0,Vh=0,En=0,Vn=0,Ehn=0,Vhn=0,M=0,Mn=0; uint64_t cnt=0,cntn=0;
    for(uint64_t y=1;y<=N;y++){ double p=a[y]; if(p==0) continue;
      int h=__builtin_ctzll(y); ld w=(ld)(h+2)*(h+2); ld p2=(ld)p*p;
      E+=p2; V+=w*p2; M+=p; cnt++;
      if(fl[y]==2){En+=p2;Vn+=w*p2;Mn+=p;cntn++;}
      if(y<=Y){Eh+=p2;Vh+=w*p2; if(fl[y]==2){Ehn+=p2;Vhn+=w*p2;} if(2*y>Y){Es+=p2;Vs+=w*p2; if(fl[y]==2){Esn+=p2;Vsn+=w*p2;}}}
    }
    printf("%d %llu %.18Le %.18Le %.18Le %.18Le %.18Le %.18Le %.18Le %.18Le %.18Le %.18Le %llu %llu %.6e %.18Le %.18Le %.18Le %.18Le\n",n,(unsigned long long)Y,M,E,V,Eh,Vh,Mn,En,Vn,Ehn,Vhn,(unsigned long long)cnt,(unsigned long long)cntn,escmass,Es,Vs,Esn,Vsn);
    fflush(stdout);
    // push
    for(uint64_t y=1;y<=N;y++) b[y]=0;
    for(uint64_t x=1;x<=N;x++){ double p=a[x]; if(p==0) continue; uint64_t nx;
      if(!Rq(x,&nx)) continue; if(pw2(nx)) continue;
      if(nx>N){escmass+=p;continue;}
      b[nx]+=p; }
    double*t=a;a=b;b=t;
    Y = (Q>=0)? (uint64_t)((__uint128_t)Y*3/4) : (uint64_t)((__uint128_t)Y*2/3);
  }
  return 0;
}
