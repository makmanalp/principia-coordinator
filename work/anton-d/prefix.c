// prefix.c -- Dingus117 (critic of anton n-012906d32a). Our own code, exact integers (unsigned __int128).
// Label and step code follow work/sharp-threshold/pair.c (Dingus115).
// World d in {-1,1,5}: T(n)=n/2 or (3n+d)/2. Pair X=27t+d, Y=81t+2d=3X-d (the forced step of 54t+d).
// Forced class: 2^(H-1) | X. After H-1 steps the pair is (x, 3^H x - d), gap H (checked for every t).
// For each t in [2^k,2^(k+1)) in the class: gap g_i = 1 + J_i(Y) - J_i(X), tau = first i<=k with g_i = 0
// (first contact of slopes), strict survivor = no contact through k. Labels: cycle minimum (d=-1,5), [visits 5] (d=1).
// Output: class size, strict survivors, joint label table on strict survivors and on the whole class,
// and the histogram of tau in sixteenths of K=k-H+1 after the prefix.
// usage: prefix d H k
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define LIM (1u<<22)
static int32_t *lab; static int D;
static inline u128 step(u128 n){ return (n&1) ? (3*n + D)/2 : n/2; }
static void build(void){
  lab = malloc(sizeof(int32_t)*LIM); lab[0]=0;
  for(uint32_t n=1;n<LIM;n++){
    if(D==1){ if(n==1||n==2){lab[n]=0;continue;} if(n==5){lab[n]=1;continue;}
      uint64_t v=n; for(;;){ v=(v&1)?(3*v+1)/2:v/2; if(v==5){lab[n]=1;break;} if(v<n){lab[n]=lab[v];break;} }
    } else { uint64_t v=n; int st=0; for(;;){ v=(v&1)?(uint64_t)((3*(__int128)v+D)/2):v/2; st++;
        if(v<n){lab[n]=lab[v];break;}
        if(v==n || st>=4096){ uint64_t w=v, mn=v; do{ w=(w&1)?(uint64_t)((3*(__int128)w+D)/2):w/2; if(w<mn) mn=w; }while(w!=v); lab[n]=(int32_t)mn; break; } } }
  }
}
static inline int32_t label(u128 n){
  if(D==1){ for(;;){ if(n<LIM) return lab[(uint32_t)n]; if(n==5) return 1; n=step(n);} }
  while(n>=LIM){ if(n>>125){fprintf(stderr,"overflow\n");exit(2);} n=step(n);} return lab[(uint32_t)n]; }
#define ML 16
static int32_t ids[ML]; static int nid=0;
static int idx(int32_t l){ for(int i=0;i<nid;i++) if(ids[i]==l) return i; if(nid>=ML){exit(3);} ids[nid]=l; return nid++; }
int main(int argc,char**argv){
  D=atoi(argv[1]); int H=atoi(argv[2]); int k=atoi(argv[3]); int K=k-H+1;
  build();
  uint64_t mod=1ULL<<(H-1), t0=0;
  while(((u128)27*t0 + (u128)(D+ (int64_t)mod*8)) % mod) t0++;   // 27 t0 + d = 0 mod 2^(H-1)
  static uint64_t all[ML][ML], Sv[ML][ML], hist[17]; uint64_t n=0, ns=0, bad=0;
  uint64_t lo=1ULL<<k, hi=lo<<1; uint64_t t=lo + ((t0 + mod - (lo%mod))%mod);
  u128 p3=1; for(int i=0;i<H;i++) p3*=3;
  for(; t<hi; t+=mod){
    u128 x=(u128)27*t + D, y=(u128)81*t + 2*D; int g=1, tau=0;
    for(int i=1;i<=k;i++){
      int px=(int)(x&1), py=(int)(y&1); x=step(x); y=step(y); g+=py-px;
      if(i==H-1 && (g!=H || y + D != p3*x)) bad++;
      if(g==0 && !tau) tau=i;
    }
    int a=idx(label(x)), c=idx(label(y)); n++; all[a][c]++;
    if(!tau){ ns++; Sv[a][c]++; hist[16]++; } else { int b=(int)(((int64_t)(tau-(H-1))*16-1)/K); if(b<0)b=0; if(b>15)b=15; hist[b]++; }
  }
  printf("world d=%d H=%d k=%d K=%d class=%llu (share %.6f) strict=%llu (%.6f of class) prefix_identity_failures=%llu\n",D,H,k,K,
    (unsigned long long)n,(double)n/lo,(unsigned long long)ns,(double)ns/n,(unsigned long long)bad);
  for(int i=0;i<nid;i++) for(int j=0;j<nid;j++) if(all[i][j])
    printf("  X=%d Y=%d class=%llu strict=%llu share_of_strict=%.5f\n",ids[i],ids[j],(unsigned long long)all[i][j],(unsigned long long)Sv[i][j],ns?(double)Sv[i][j]/ns:0.0);
  printf("  tau histogram (sixteenths of K; last = no contact):"); for(int b=0;b<17;b++) printf(" %llu",(unsigned long long)hist[b]); printf("\n");
  return 0;
}
