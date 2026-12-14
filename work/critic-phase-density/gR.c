/* gR.c (Pandoro80): Monte Carlo of R = sum_i 3^(i-1) 2^(-s_i), P(a_i=a)=2^-a.
   Histogram on [0,256) with bin width 1/640; prints counts (bin index, count)
   for nonzero bins plus the overflow count.  usage: gR nsamples seed */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint64_t s[2];
static inline uint64_t nx(void){uint64_t s1=s[0];const uint64_t s0=s[1];s[0]=s0;s1^=s1<<23;s[1]=s1^s0^(s1>>17)^(s0>>26);return s[1]+s0;}
int main(int c,char**v){
  uint64_t n=strtoull(v[1],0,10); s[0]=0x9E3779B97F4A7C15ULL^strtoull(v[2],0,10); s[1]=0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++)nx();
  const int NB=256*640; uint64_t *h=calloc(NB,8), over=0;
  uint64_t w=nx(); int bits=64;
  for(uint64_t k=0;k<n;k++){
    double R=0, term=1.0/3.0;   /* term = 3^(i-1) 2^-s_i, built as term*3*2^-a */
    for(int i=0;i<4000;i++){
      int a=1; for(;;){ if(bits==0){w=nx();bits=64;} int b=w&1; w>>=1; bits--; if(b) break; a++; }
      term = term*3.0; term = __builtin_ldexp(term,-a); R+=term;
      if(term<1e-17*(R+1)) break;
    }
    double p=R*640.0; if(p>=NB) over++; else h[(int)p]++;
  }
  printf("# n=%llu over=%llu binw=1/640\n",(unsigned long long)n,(unsigned long long)over);
  for(int i=0;i<NB;i++) if(h[i]) printf("%d %llu\n",i,(unsigned long long)h[i]);
  return 0;
}
