// For B = 10 mod 144 in [lo,hi]: exact S(B) (all request rays, fuel Nat.size), exact shortcut-orbit sup of B and of 9B-1.
// Histogram of sup/B^2 by powers of 2, for all B and for B in S.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
#define TB (1u<<24)
static uint64_t *mx;
static inline int size128(u128 n){int s=0; while(n){s++;n>>=1;} return s;}
static int drops(u128 n){ int f=size128(n); u128 x=n; for(int i=0;i<=f;i++){ if(x>0&&x<n) return 1; x=(x&1)?(3*x+1)/2:x/2; } return 0; }
static u128 sup(u128 x){ u128 m=x; while(x>=TB){ x=(x&1)?(3*x+1)/2:x/2; if(x>m)m=x; if(m>>126){fprintf(stderr,"ovf\n");exit(1);} } if(mx[(uint64_t)x]>m)m=mx[(uint64_t)x]; return m; }
#define NJ 22
int main(int argc,char**argv){
  uint64_t lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  mx=malloc(sizeof(uint64_t)*TB); mx[0]=0; mx[1]=2;
  for(uint32_t v=2;v<TB;v++){ u128 x=v, m=v; while(x>=v){ x=(x&1)?(3*x+1)/2:x/2; if(x>m)m=x; } if(mx[(uint64_t)x]>m)m=mx[(uint64_t)x]; mx[v]=(uint64_t)m; }
  uint64_t B0=lo+((10+144-lo%144)%144); uint64_t nb=(hi>=B0)?(hi-B0)/144+1:0;
  uint8_t *bs=calloc(nb/8+1,1);
  FILE*f=fopen("rays.txt","r"); unsigned long long sb,ss,pb,ps; unsigned long nS=0;
  while(fscanf(f,"%llu %llu %llu %llu",&sb,&ss,&pb,&ps)==4){
    if(pb>hi) continue; uint64_t t=0; if(pb<B0) t=(B0-pb+ps-1)/ps;
    for(;;t++){ u128 c=(u128)pb+(u128)ps*t; if(c>hi)break; if(c%144!=10) continue; u128 s=(u128)sb+(u128)ss*t;
      if(!drops(s)){ uint64_t i=((uint64_t)c-B0)/144; if(!(bs[i>>3]>>(i&7)&1)){bs[i>>3]|=1<<(i&7); nS++;} } }
  }
  static unsigned long h[2][2][NJ]; memset(h,0,sizeof h);
  unsigned long both=0;
  for(uint64_t i=0;i<nb;i++){ uint64_t B=B0+144*i; int s=bs[i>>3]>>(i&7)&1; u128 B2=(u128)B*B;
    u128 a[2]; a[0]=sup(B); a[1]=sup((u128)9*B-1);
    for(int arm=0;arm<2;arm++){ // largest j<NJ ... count thresholds sup > B^2 / 2^j
      for(int j=0;j<NJ;j++){ if((a[arm]>>(126-j))==0 ? (a[arm]<<j)>B2 : 1){ for(int k=j;k<NJ;k++){h[0][arm][k]++; if(s)h[1][arm][k]++;} break; } }
      if(s && a[arm]*16>B2) printf("S-hit B=%llu arm=%d sup/B^2=%.6f\n",(unsigned long long)B,arm,(double)a[arm]/(double)B2);
      if(a[arm]>B2) printf("ESCAPE B=%llu arm=%d S=%d sup/B^2=%.6f\n",(unsigned long long)B,arm,s,(double)a[arm]/(double)B2);
    }
  }
  printf("RANGE %llu %llu nB=%llu nS=%lu\n",(unsigned long long)lo,(unsigned long long)hi,(unsigned long long)nb,nS);
  for(int j=0;j<NJ;j++) printf("j=%d all:L=%lu U=%lu  S:L=%lu U=%lu\n",j,h[0][0][j],h[0][1][j],h[1][0][j],h[1][1][j]);
  return 0;
}
