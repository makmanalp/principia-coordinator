// pair.c -- Dingus115, part m-8f883c9d3258. Our own code; exact integers (unsigned __int128).
// World d in {-1,1,5}: T(n) = n/2 (n even), (3n+d)/2 (n odd).
// Pair P(t) = 27t+b, Q(t) = 54t+b (b odd). Q is odd, one forced step: Q' = 81t + (3b+d)/2.
// For t in [2^k, 2^(k+1)): run x=P(t), y=Q'(t) for k common steps ("clock k"), tracking
//   h = (#odd steps of x) - (#odd steps of y) - 1   (so slope(x)/slope(y) = 3^h),
//   bal  = a balanced merger happened (x==y and h==0 at some step i<=k),
//   hneg = h <= -1 at every step i<=k.
// Then follow both orbits to their labels. Label: cycle minimum (worlds -1, 5) or [visits 5] (world 1).
// Output: joint label table for all t, for t without balanced merger (E), and for t with hneg (E-).
// usage: pair d b k [samples seed]   (samples=0: exhaustive)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define LIM (1u<<22)
static int32_t *lab; static int D;
static inline u128 step(u128 n){ return (n&1) ? (3*n + D)/2 : n/2; }
static void build(void){
  lab = malloc(sizeof(int32_t)*LIM);
  lab[0]=0;
  for(uint32_t n=1;n<LIM;n++){
    if(D==1){ // visits 5
      if(n==1||n==2){lab[n]=0;continue;} if(n==5){lab[n]=1;continue;}
      uint64_t v=n; for(;;){ v=(v&1)?(3*v+1)/2:v/2; if(v==5){lab[n]=1;break;} if(v<n){lab[n]=lab[v];break;} }
    } else {
      // follow the orbit until it drops below n (label known) or, after 4096 steps without a drop,
      // until it is on a cycle (the orbit of n may enter a cycle whose minimum exceeds n, e.g. 3 -> 19 in 3x+5)
      uint64_t v=n; int st=0; for(;;){ v=(v&1)?(uint64_t)((3*(__int128)v+D)/2):v/2; st++;
        if(v<n){lab[n]=lab[v];break;}
        if(v==n || st>=4096){ uint64_t w=v, mn=v; do{ w=(w&1)?(uint64_t)((3*(__int128)w+D)/2):w/2; if(w<mn) mn=w; }while(w!=v); lab[n]=(int32_t)mn; break; } }
    }
  }
}
static inline int32_t label(u128 n){
  if(D==1){ for(;;){ if(n<LIM) return lab[(uint32_t)n]; if(n==5) return 1; n=step(n);} }
  while(n>=LIM){ if(n>>125){fprintf(stderr,"overflow\n");exit(2);} n=step(n);} return lab[(uint32_t)n]; }
static uint64_t sm; static uint64_t rnd(void){ uint64_t z=(sm+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31);}
#define ML 16
static int32_t ids[ML]; static int nid=0;
static int idx(int32_t l){ for(int i=0;i<nid;i++) if(ids[i]==l) return i; if(nid>=ML){fprintf(stderr,"too many labels\n");exit(3);} ids[nid]=l; return nid++; }
int main(int argc,char**argv){
  D=atoi(argv[1]); int b=atoi(argv[2]); int k=atoi(argv[3]);
  uint64_t samples = argc>4 ? strtoull(argv[4],0,10) : 0; sm = argc>5 ? strtoull(argv[5],0,10) : 12345;
  build();
  static uint64_t all[ML][ML], E[ML][ML], Em[ML][ML];
  uint64_t tot=0, nE=0, nEm=0, nacc=0;
  // survival at intermediate clocks m (no balanced merger within m steps), m = 1..k
  static uint64_t surv[130];
  uint64_t lo=1ULL<<k, cnt = samples? samples : lo;
  for(uint64_t j=0;j<cnt;j++){
    uint64_t t = samples ? (lo | (rnd() & (lo-1))) : lo + j;
    u128 x = (u128)27*t + b; u128 y = (u128)81*t + (3*b+D)/2;
    int h=-1, bal=0, hneg=1, acc=0, mt=k+1;
    for(int i=1;i<=k;i++){
      int px=(int)(x&1), py=(int)(y&1); x=step(x); y=step(y); h+=px-py;
      if(h>-1) hneg=0;
      if(x==y){ if(h==0){ bal=1; mt=i; break;} else acc=1; }
    }
    for(int m=1;m<mt && m<=k;m++) surv[m]++;
    int a = idx(label(x)), c = bal ? a : idx(label(y));
    tot++; all[a][c]++;
    if(!bal){ nE++; E[a][c]++; if(acc) nacc++; }
    if(hneg){ nEm++; Em[a][c]++; }
  }
  printf("world d=%d pair (27t%+d, 54t%+d) k=%d %s n=%llu  noBalMerge=%llu (%.6f)  hneg=%llu (%.6f)  accidentalEq_in_E=%llu\n",
    D,b,b,k,samples?"SAMPLED":"EXHAUSTIVE",(unsigned long long)tot,(unsigned long long)nE,(double)nE/tot,(unsigned long long)nEm,(double)nEm/tot,(unsigned long long)nacc);
  printf("labels:"); for(int i=0;i<nid;i++) printf(" %d",ids[i]); printf("\n");
  printf("surv(m) m=4,8,..:"); for(int m=4;m<=k;m+=4) printf(" %d:%.5f",m,(double)surv[m]/tot); printf("\n");
  for(int i=0;i<nid;i++) for(int j2=0;j2<nid;j2++) if(all[i][j2])
    printf("  P=%d Q=%d  all=%llu  E=%llu  Eminus=%llu\n",ids[i],ids[j2],(unsigned long long)all[i][j2],(unsigned long long)E[i][j2],(unsigned long long)Em[i][j2]);
  return 0;
}
