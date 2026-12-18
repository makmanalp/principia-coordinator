// osc.c -- Dingus136. Oscillation of the Syracuse density between levels k and k+1:
// L1 = mean_c' |phi_{k+1}(c') - phi_k(c' mod 3^k)| / (3/2)  (total variation x2 style), L2, and
// child/parent ratio statistics on low classes. Same engine as phik.c.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef double R;
int main(int argc,char**argv){
  int K=atoi(argv[1]);
  R *prev=malloc(sizeof(R)); prev[0]=1.0; uint64_t Mp=1;
  for(int k=1;k<=K;k++){
    uint64_t M=Mp*3, N=2*Mp; R *cur=calloc(M,sizeof(R));
    uint64_t x=1; R u=0.0;
    for(uint64_t s=0;s<N+200;s++){ R psi=0.0; if(x%3==1) psi=3.0*prev[(x-1)/3]; u=0.5*(u+psi); x=(x&1)?(x+M)>>1:x>>1; cur[x]=u; }
    if(k>=2){
      R l1=0,l2=0; // over unit classes mod M
      // low-class stats: parents with phi_{k-1} < t : mean and min of (min child / parent), mean of max rel spread
      R tl[3]={0.15,0.3,1e9}; R sumr[3]={0},minr[3]={9,9,9},maxr[3]={0}; uint64_t n[3]={0};
      for(uint64_t c=0;c<Mp;c++){ if(c%3==0) continue; R p=prev[c]; R a=cur[c],b=cur[c+Mp],d=cur[c+2*Mp];
        l1+=fabs(a-p)+fabs(b-p)+fabs(d-p); l2+=(a-p)*(a-p)+(b-p)*(b-p)+(d-p)*(d-p);
        R mn=a<b?a:b; if(d<mn) mn=d; R r=mn/p;
        for(int t=0;t<3;t++) if(p<tl[t]){ sumr[t]+=r; n[t]++; if(r<minr[t]) minr[t]=r; if(r>maxr[t]) maxr[t]=r; } }
      printf("k %d->%d  L1osc %.6e  L2osc %.6e | minchild/parent on parents<0.15: n=%llu mean %.4f min %.4f max %.4f | <0.3: mean %.4f | all: mean %.4f min %.4f\n",
        k-1,k,l1/(R)M, sqrt(l2/(R)M),(unsigned long long)n[0],n[0]?sumr[0]/n[0]:0,minr[0],maxr[0],n[1]?sumr[1]/n[1]:0,sumr[2]/n[2],minr[2]);
      fflush(stdout);
    }
    free(prev); prev=cur; Mp=M;
  }
  return 0;
}
