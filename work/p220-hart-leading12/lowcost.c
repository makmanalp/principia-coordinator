/* Independent replay of the low-input bound of n-b6a4fcb3a1 Part III (Pandoro220), from its statement:
   for odd 3 <= z < 2^N, cost(z) = sum over odd inputs u > 1 on the 3x+1 shortcut path z -> 1 of ceil(2^30/(3u)).
   Claim checked: max cost <= 246911766 for N = 27 (i.e. sum 1/(3u) < 0.22996).
   Also reports max of the real correction G = sum ln(1+1/(3u)) (its argmax), via a second pass.
   usage: lowcost N   (memory: 2^(N-1) uint32) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
int main(int argc,char**argv){
  int N=atoi(argv[1]); uint64_t L=1ULL<<N;
  uint32_t *m=calloc(L/2,4); /* m[(w-1)/2] = cost of odd w */
  double *g=calloc(L/2,sizeof(float)>0?sizeof(float):4); float *gf=(float*)g; /* real G in float */
  uint64_t best=0,arg=0; double gbest=0; uint64_t garg=0; uint64_t maxpeak=0;
  m[0]=0; gf[0]=0; /* z=1 */
  for(uint64_t z=3; z<L; z+=2){
    uint64_t v=z, c=0; double gg=0;
    while(1){
      if(v&1){ if(v>1){ c += (uint64_t)((1ULL<<30)+3*v-1)/(3*v); gg += log1p(1.0/(3.0*(double)v)); }
               if(v>(1ULL<<62)/3){ fprintf(stderr,"overflow guard at z=%llu\n",(unsigned long long)z); return 1;}
               v=(3*v+1)/2; }
      else v>>=1;
      if(v>maxpeak) maxpeak=v;
      if(v<z){ while(!(v&1)) v>>=1; c+=m[(v-1)/2]; gg+=gf[(v-1)/2]; break; }
    }
    if(c>0xffffffffULL){ fprintf(stderr,"cost overflow\n"); return 1; }
    m[(z-1)/2]=(uint32_t)c; gf[(z-1)/2]=(float)gg;
    if(c>best){best=c;arg=z;}
    if(gg>gbest){gbest=gg;garg=z;}
  }
  printf("N=%d  max integer cost %llu at z=%llu  (/2^30 = %.6f; claim 246911766 = %.6f)\n",N,(unsigned long long)best,(unsigned long long)arg,best/1073741824.0,246911766/1073741824.0);
  printf("max real G (float memo) %.6f at z=%llu ; ln(3/2)=%.6f ; peak value seen %llu\n",gbest,(unsigned long long)garg,log(1.5),(unsigned long long)maxpeak);
  return 0;
}
