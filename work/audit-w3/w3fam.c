// w3fam.c -- Dingus118 (audit of W (3), anton n-94f0448673). Our own code, exact integers.
// Label code (build/label) follows work/anton-d/prefix.c (Dingus117) / work/sharp-threshold/pair.c (Dingus115).
// W (3) in its own family: X_n(i) = floor(2^{dn} c_i U). For index gap D the two starts are
//   (floor(x), floor(lam x)),  lam = c_{i+D}/c_i = 3^(D+r) / 4^r,  r = floor(theta D) or r+1  (lam in [1,4/3) or (3/4,1)).
// Here x runs over n + 1/4 and n + 3/4 for every integer n in [2^k, 2^k * 4/3)  (two-point quadrature of U uniform;
// the pair is constant on each piece, so this is an exact count on a lattice of U, not a sample).
// floor(lam x) = floor(3^a (4n+s) / 4^(r+1)) is computed with 6x64-bit limbs, exactly.
// World d in {1,-1,5}: T(n) = n/2 or (3n+d)/2. Labels: [visits 5] (d=1), cycle minimum (d=-1, 5).
// Output: joint label table; for each ordered label pair (v,w), v!=w: share and share/(rho_v rho_w), and the
// prediction 2Phi(D/sqrt(n))-1 with n = k/d0, d0 = 2 - log2(3).
// usage: w3fam d k D [alt]      alt=1 uses r = floor(theta D)+1
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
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
#define NL 6
static uint64_t P[NL];           // 3^a
static uint64_t mulshift(uint64_t m, int sh){   // floor(P*m / 2^sh), must fit in 64 bits
  uint64_t t[NL+1]; u128 c=0;
  for(int i=0;i<NL;i++){ c += (u128)P[i]*m; t[i]=(uint64_t)c; c>>=64; } t[NL]=(uint64_t)c;
  int w=sh/64, b=sh%64; uint64_t lo=t[w], hi=(w+1<=NL)?t[w+1]:0;
  for(int i=w+2;i<=NL;i++) if(t[i]){fprintf(stderr,"too big\n");exit(4);}
  if(b==0){ if(hi){fprintf(stderr,"too big\n");exit(4);} return lo; }
  if(hi>>b){fprintf(stderr,"too big\n");exit(4);}
  return (lo>>b) | (hi<<(64-b));
}
int main(int argc,char**argv){
  D=atoi(argv[1]); int k=atoi(argv[2]); int gap=atoi(argv[3]); int alt=argc>4?atoi(argv[4]):0;
  double g=log2(3.0), d0=2-g, th=g/d0; int r=(int)floor(th*gap)+alt, a=gap+r;
  for(int i=0;i<NL;i++)P[i]=0; P[0]=1;
  for(int j=0;j<a;j++){ u128 c=0; for(int i=0;i<NL;i++){ c+=(u128)P[i]*3; P[i]=(uint64_t)c; c>>=64; } if(c){fprintf(stderr,"P overflow\n");return 5;} }
  build();
  static uint64_t tab[ML][ML]; uint64_t tot=0, m1[ML]={0}, m2[ML]={0};
  uint64_t lo=1ULL<<k, hi=lo + lo/3;
  for(uint64_t n=lo;n<hi;n++){
    int la=idx(label(n));
    for(int s=1;s<=3;s+=2){ uint64_t y=mulshift(4*n+s, 2*r+2); int lb=idx(label(y)); tab[la][lb]++; m1[la]++; m2[lb]++; tot++; }
  }
  double nn=k/d0, z=gap/sqrt(nn), pred=erf(z/sqrt(2.0));
  printf("world d=%d k=%d gap D=%d r=%d lam=3^%d/4^%d=%.6f  n=k/d=%.1f D/sqrt(n)=%.3f  W(3) factor 2Phi-1=%.4f  samples=%llu\n",
     D,k,gap,r,a,r,exp(a*log(3.0)-r*log(4.0)),nn,z,pred,(unsigned long long)tot);
  for(int i=0;i<nid;i++) for(int j=0;j<nid;j++) if(i!=j && m1[i] && m2[j]){
    double sh=(double)tab[i][j]/tot, pr=((double)m1[i]/tot)*((double)m2[j]/tot);
    if(pr>1e-4) printf("  B1=%d B2=%d count=%llu share=%.6f rho1*rho2=%.6f ratio=%.4f\n",ids[i],ids[j],(unsigned long long)tab[i][j],sh,pr,sh/pr);
  }
  return 0;
}
