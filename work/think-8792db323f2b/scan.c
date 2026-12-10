// For every B = 10 mod 144 in [lo,hi]: exact sup of the shortcut orbit of B, compared with B^2.
// Prints every B with sup > B^2/64 and the maximum of sup/B^2 seen. unsigned __int128 throughout.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define TB (1u<<24)
static uint64_t *mx;
int main(int argc,char**argv){
  uint64_t lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  mx=malloc(sizeof(uint64_t)*TB); mx[0]=0; mx[1]=2; // orbit of 1: 1,2,1 -> sup 2
  for(uint32_t v=2;v<TB;v++){ u128 x=v, m=v; while(x>=v){ x=(x&1)?(3*x+1)/2:x/2; if(x>m)m=x; if(x<v)break;} if(mx[(uint64_t)x]>m)m=mx[(uint64_t)x]; if(m>>64){fprintf(stderr,"ovf\n");return 1;} mx[v]=(uint64_t)m; }
  uint64_t B=lo+((10+144-lo%144)%144); double best=0; uint64_t bestB=0; unsigned long cnt=0;
  for(;B<=hi;B+=144){
    u128 x=B,m=B; 
    while(x>=TB){ x=(x&1)?(3*x+1)/2:x/2; if(x>m)m=x; if(m>>126){fprintf(stderr,"ovf at %llu\n",(unsigned long long)B);return 1;} }
    if(mx[(uint64_t)x]>m)m=mx[(uint64_t)x];
    u128 B2=(u128)B*B;
    double r=(double)m/(double)B2;
    if(r>best){best=r;bestB=B;}
    if(m*64>B2){ cnt++; printf("B=%llu sup/B^2=%.6f exceeds=%d\n",(unsigned long long)B,r,(int)(m>B2)); }
  }
  printf("range [%llu,%llu]: listed=%lu best ratio %.6f at B=%llu\n",(unsigned long long)lo,(unsigned long long)hi,cnt,best,(unsigned long long)bestB);
  return 0;
}
