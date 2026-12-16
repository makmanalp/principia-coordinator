// surg.c -- Dingus120 (part m-94bacc7c9446). Our own code, exact integers (unsigned __int128 with overflow guard).
// Step and survivor code follow work/anton-d/prefix.c (Dingus117).
// One-point surgery world T_u: T_u = T (shortcut 3x+1 map) except T_u(u) = n*(u), n*(u) = least n whose T-orbit contains u.
// Label g_u(n) = 0 iff the T-orbit of n contains u (n in Z_u), else 1 (n reaches 1 in T_u; all n here reach 1 under T).
// mode "info u":  n*(u), J = steps from n* to u, check T^i n* >= n* for i<=J, density of Z_u below 2^24.
// mode "oct u kmin kmax": per octave k: #Z_u in [2^k,2^(k+1)), and for the pair X=27t+1, Y=81t+2 (t in the octave):
//   zX,zY (# with X in Z, Y in Z), D10 (X reaches, Y in Z), D01, strict survivors S (1+J_i(Y)-J_i(X)>0, i<=k), D10-, D01-.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
#define LIM (1u<<26)
static uint8_t *lab; static uint64_t U;
static inline u128 step(u128 n){ return (n&1) ? (3*n + 1)/2 : n/2; }
static void build(void){
  lab = malloc(LIM); lab[0]=0;
  for(uint32_t n=1;n<LIM;n++){
    if(n==U){lab[n]=1;continue;} if(n==1){lab[n]=0;continue;}
    u128 v=n; for(;;){ v=step(v); if(v==U){lab[n]=1;break;} if(v<n){lab[n]=lab[(uint32_t)v];break;} if(v>>120){fprintf(stderr,"overflow\n");exit(2);} }
  }
}
static inline int inZ(u128 n){ while(n>=LIM){ if(n>>120){fprintf(stderr,"overflow\n");exit(2);} n=step(n);} return lab[(uint32_t)n]; }
int main(int argc,char**argv){
  U=strtoull(argv[2],0,10); if(U>=LIM){fprintf(stderr,"u too large\n");return 1;}
  build();
  if(!strcmp(argv[1],"info")){
    uint32_t ns=1; while(!lab[ns]) ns++;
    u128 v=ns; int J=0, ok=1; while(v!=U){ v=step(v); J++; if(v<ns) ok=0; }
    uint64_t c=0; for(uint32_t n=1;n<(1u<<24);n++) c+=lab[n];
    printf("u=%llu nstar=%u J=%d future>=nstar:%d  log2(nstar)=%.3f J/log2=%.2f  dens(Z_u)<2^24=%.6f  T(u)=%llu\n",
      (unsigned long long)U, ns, J, ok, log2((double)ns), J/log2((double)ns), c/16777216.0, (unsigned long long)step(U));
    return 0;
  }
  int k0=atoi(argv[3]), k1=atoi(argv[4]);
  printf("# u=%llu\n# k  #Z_oct  zX  zY  D10  D01  S  D10-  D01-  sqrt(k)D10/2^k  sqrt(k)D01/2^k  D10-/S  D01-/S\n",(unsigned long long)U);
  for(int k=k0;k<=k1;k++){
    uint64_t lo=1ULL<<k, hi=lo<<1, zo=0,zX=0,zY=0,d10=0,d01=0,S=0,s10=0,s01=0;
    for(uint64_t n=lo;n<hi;n++) zo+=inZ(n);
    for(uint64_t t=lo;t<hi;t++){
      u128 x=(u128)27*t+1, y=(u128)81*t+2; int g=1, surv=1;
      for(int i=1;i<=k;i++){ int px=(int)(x&1), py=(int)(y&1); x=step(x); y=step(y); g+=py-px; if(g<=0) surv=0; }
      // values stay >= 2^k*27/2^k > u? not guaranteed: detect a pass through u during the first k steps separately
      int a=inZ((u128)27*t+1), b=inZ((u128)81*t+2);
      zX+=a; zY+=b; if(!a&&b) d10++; if(a&&!b) d01++;
      if(surv){ S++; if(!a&&b) s10++; if(a&&!b) s01++; }
    }
    double sk=sqrt((double)k)/(double)lo;
    printf("%d %llu %llu %llu %llu %llu %llu %llu %llu %.5f %.5f %.5f %.5f\n",k,(unsigned long long)zo,(unsigned long long)zX,(unsigned long long)zY,
      (unsigned long long)d10,(unsigned long long)d01,(unsigned long long)S,(unsigned long long)s10,(unsigned long long)s01,d10*sk,d01*sk,S?(double)s10/S:0,S?(double)s01/S:0);
    fflush(stdout);
  }
  return 0;
}
