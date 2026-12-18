// neff.c -- Dingus136. Alongside phi_k, the second-moment field Q_k(c) = 3^{2k} * sum over words w landing in c of 4^{-s(w)}
// (weights omega_w = 3^k 2^{-s(w)}): Q_k(c) = (1/4) Q_k(2c) + (9/4)[c=2 mod 3] Q_{k-1}((2c-1)/3).
// N_eff(c) = phi_k(c)^2 / Q_k(c) = participation number of the words landing in class c.
// Prints, per k: argmin phi, its N_eff, its largest-word fraction bound sqrt(Q)/phi; stats over low classes;
// and the regression of the best-child gain delta = 1 - min child/parent against 1/sqrt(N_eff(parent)).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef double R;
static int cmp(const void*a,const void*b){ R x=*(R*)a,y=*(R*)b; return x<y?-1:x>y; }
int main(int argc,char**argv){
  int K=atoi(argv[1]);
  R *pp=malloc(sizeof(R)), *pq=malloc(sizeof(R)); pp[0]=1.0; pq[0]=1.0; uint64_t Mp=1;
  for(int k=1;k<=K;k++){
    uint64_t M=Mp*3, N=2*Mp; R *cp=calloc(M,sizeof(R)), *cq=calloc(M,sizeof(R));
    uint64_t x=1; R u=0.0, v=0.0;
    for(uint64_t s=0;s<N+400;s++){ R psi=0.0, chi=0.0; if(x%3==1){ psi=3.0*pp[(x-1)/3]; chi=9.0*pq[(x-1)/3]; }
      u=0.5*(u+psi); v=0.25*(v+chi); x=(x&1)?(x+M)>>1:x>>1; cp[x]=u; cq[x]=v; }
    // stats at level k-1 parents vs level k children
    if(k>=3){
      R mn=1e300; uint64_t am=0; for(uint64_t c=0;c<Mp;c++) if(c%3 && pp[c]<mn){mn=pp[c];am=c;}
      R ne=pp[am]*pp[am]/pq[am];
      // low parents: phi < 1.5*min
      uint64_t n=0; R sl=0, sd=0, sx=0; R *buf=malloc(sizeof(R)*200000); uint64_t nb=0;
      R sxy=0,sxx=0; 
      for(uint64_t c=0;c<Mp;c++){ if(c%3==0) continue; R p=pp[c]; if(p>=1.5*mn) continue;
        R a=cp[c],b=cp[c+Mp],d=cp[c+2*Mp]; R m3=a<b?a:b; if(d<m3)m3=d; R del=1.0-m3/p; R xx=sqrt(pq[c])/p;
        n++; sl+=log(p*p/pq[c]); sd+=del; sx+=xx; sxy+=del*xx; sxx+=xx*xx; if(nb<200000) buf[nb++]=p*p/pq[c]; }
      qsort(buf,nb,sizeof(R),cmp);
      printf("level %d: min %.6f at %llu  Neff(argmin) %.3e  | low parents (phi<1.5min): n=%llu  median Neff %.3e  min Neff %.3e  mean delta %.4f  mean 1/sqrtNeff %.4f  slope delta~x %.3f\n",
        k-1,mn,(unsigned long long)am,ne,(unsigned long long)n,buf[nb/2],buf[0],sd/n,sx/n,sxy/sxx);
      free(buf); fflush(stdout);
    }
    free(pp); free(pq); pp=cp; pq=cq; Mp=M;
  }
  return 0;
}
