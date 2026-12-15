// pat.c  (Dingus112, 15 Dec 2026)  pattern frequencies of T-invariant labels along affine forms.
// World d: T(x) = x/2 (x even), (3x+d)/2 (x odd).  d in {1,-1,5}.
// Labels (one byte per x < 2^TB):
//   world 1 : bit j = "orbit of x visits V[j]"   (invariant under T above max V)
//   else    : bit j = "orbit of x ends in the j-th cycle" (cycles numbered by increasing minimum)
// Forms: A0=x, A1=5x+1, A2=7x-2, A3=25x+3 (four different parts prime to 6: 1,5,7,25)
//        A4=3x+1 (same group as A0), A5=x+1 (same group as A0), A6=15x+4 (same group as A1)
// Output per label bit: 16 cell counts over (A0,A1,A2,A3) and disagreement counts A0/A4, A0/A5, A1/A6.
// usage: pat d TB full k        (all x in [2^k,2^(k+1)))
//        pat d TB sample k N seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
static int d; static uint64_t LIM; static uint8_t *lab;
static const uint64_t V[8] = {5,13,17,11,7,40,53,23};
static inline uint8_t look(u128 y){
  while (y >= LIM){
    if (y >> 125) { fprintf(stderr,"overflow128\n"); exit(4); }
    if ((uint64_t)y & 1) y = (3*y + (u128)(__int128)d) >> 1; else y >>= 1;
  }
  return lab[(uint64_t)y];
}
static uint64_t sm_state;
static inline uint64_t splitmix(void){ uint64_t z=(sm_state+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31);}
int main(int argc,char**argv){
  if(argc<5){fprintf(stderr,"usage\n");return 1;}
  d=atoi(argv[1]); int TB=atoi(argv[2]); LIM=1ULL<<TB; int full=!strcmp(argv[3],"full"); int k=atoi(argv[4]);
  lab=calloc(LIM,1); if(!lab){fprintf(stderr,"mem\n");return 1;}
  int ncyc=0; uint64_t cycmin[8];
  for(uint64_t x=1;x<LIM;x++){
    uint64_t y=x; uint8_t acc=0; int steps=0;
    if(d==1) for(int j=0;j<8;j++) if(x==V[j]) acc|=1<<j;
    for(;;){
      if(y&1){ if(y>(UINT64_MAX-8)/3){fprintf(stderr,"overflow at %llu\n",(unsigned long long)x);return 2;} y=(3*y+d)>>1;} else y>>=1;
      if(y<x){ lab[x]=acc|lab[y]; break; }
      if(d==1 && y==x){ lab[x]=acc; cycmin[ncyc++]=x; break; }
      if(d==1) for(int j=0;j<8;j++) if(y==V[j]) acc|=1<<j;
      if(d!=1 && (y==x || ++steps>64)){
        // x never dips below itself in 64 steps (or is periodic): find the cycle it enters (Floyd), take its minimum
        uint64_t a=x,b=x;
        do { a=(a&1)?(3*a+d)>>1:a>>1; b=(b&1)?(3*b+d)>>1:b>>1; b=(b&1)?(3*b+d)>>1:b>>1; if(a<x) break; } while(a!=b);
        if(a<x){ lab[x]=lab[a]; break; }
        uint64_t m=a,c=a; do { c=(c&1)?(3*c+d)>>1:c>>1; if(c<m) m=c; } while(c!=a);
        int id=-1; for(int i=0;i<ncyc;i++) if(cycmin[i]==m) id=i;
        if(id<0){ if(ncyc>=8){fprintf(stderr,"too many cycles\n");return 3;} id=ncyc; cycmin[ncyc++]=m; }
        lab[x]=1<<id; break;
      }
    }
  }
  printf("world %d TB %d cycles(min):",d,TB); for(int i=0;i<ncyc&&i<8;i++) printf(" %llu",(unsigned long long)cycmin[i]); printf("\n");
  // table densities on the top half of the table
  { uint64_t c[8]={0}; for(uint64_t x=LIM/2;x<LIM;x++){uint8_t b=lab[x]; for(int j=0;j<8;j++) c[j]+=(b>>j)&1;}
    printf("tabledens"); for(int j=0;j<8;j++) printf(" %.6f",(double)c[j]/(LIM/2)); printf("\n"); }
  static uint64_t cell[8][16], dis[8][3]; uint64_t N=0;
  u128 lo=((u128)1)<<k; uint64_t n = full? (uint64_t)lo : strtoull(argv[5],0,10); if(!full) sm_state=strtoull(argv[6],0,10);
  for(uint64_t i=0;i<n;i++){
    u128 X;
    if(full) X=lo+i; else { u128 r=((u128)splitmix()<<64)|splitmix(); X = lo + (r & (lo-1)); }
    uint8_t l0=look(X), l1=look(5*X+1), l2=look(7*X-2), l3=look(25*X+3), l4=look(3*X+1), l5=look(X+1), l6=look(15*X+4);
    for(int j=0;j<8;j++){
      int c=((l0>>j)&1)|(((l1>>j)&1)<<1)|(((l2>>j)&1)<<2)|(((l3>>j)&1)<<3);
      cell[j][c]++; dis[j][0]+=((l0^l4)>>j)&1; dis[j][1]+=((l0^l5)>>j)&1; dis[j][2]+=((l1^l6)>>j)&1;
    }
    N++;
  }
  printf("N %llu k %d mode %s\n",(unsigned long long)N,k,argv[3]);
  for(int j=0;j<8;j++){ printf("bit %d cells",j); for(int c=0;c<16;c++) printf(" %llu",(unsigned long long)cell[j][c]);
    printf(" dis %llu %llu %llu\n",(unsigned long long)dis[j][0],(unsigned long long)dis[j][1],(unsigned long long)dis[j][2]); }
  return 0;
}
