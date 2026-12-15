// Finite certificate test for P(s) of the finite choice lemma (own code, Dingus109).
// v_0=1, v_i(y)=max(1, sum_{a<=AMAX allowed} exp(-tau)*(3 p_q(a))^s * v_{i-1}(R_a(y))), R_a(y)=(2^a y-1)/3,
// allowed iff 2^a y = 4 or 7 mod 9. v_i depends on y mod 3^(i+1). P(s) holds iff some D has v_D>1 at every unit.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
int main(int argc,char**argv){
  double q=atof(argv[1]),s=atof(argv[2]),tau=atof(argv[3]); int DMAX=atoi(argv[4]); int AMAX=argc>5?atoi(argv[5]):60;
  double H=-log(1-q)-(1/(1-q)-1)*log(q);
  printf("q=%g s=%g tau=%g H-log3=%.4f (1-s)(H-log3)=%.4f AMAX=%d\n",q,s,tau,H-log(3),(1-s)*(H-log(3)),AMAX);
  double wt[128]; for(int a=1;a<=AMAX;a++) wt[a]=exp(-tau)*pow(3*(1-q)*pow(q,a-1),s);
  int64_t Mp=3; double*vp=malloc(3*sizeof(double)); vp[0]=vp[1]=vp[2]=1.0;
  for(int i=1;i<=DMAX;i++){
    int64_t M=Mp*3; double*v=malloc(M*sizeof(double));
    double mn=1e300,mx=0,sum=0; int64_t nfail=0,nu=0; int64_t fails[8];
    for(int64_t y=0;y<M;y++){ if(y%3==0){v[y]=0;continue;}
      double acc=0; int64_t t=y;
      for(int a=1;a<=AMAX;a++){ t=(2*t)%M; int r=t%9; if(r==4||r==7) acc+=wt[a]*vp[(t-1)/3]; }
      if(acc<mn)mn=acc; double vv=acc>1?acc:1; v[y]=vv; if(vv>mx)mx=vv; sum+=vv; nu++;
      if(vv<=1.0){ if(nfail<8)fails[nfail]=y; nfail++; }
    }
    printf("D=%2d units=%10lld min Lv=%.4f frac(v_D<=1)=%.6f nfail=%lld mean v=%.4f max v=%.3f\n",i,(long long)nu,mn,(double)nfail/nu,(long long)nfail,sum/nu,mx);
    if(nfail&&nfail<=8){printf("   failing residues:");for(int k=0;k<nfail;k++)printf(" %lld",(long long)fails[k]);printf("\n");}
    fflush(stdout);
    free(vp); vp=v; Mp=M;
    if(nfail==0){ double mnv=1e300; for(int64_t y=0;y<M;y++) if(y%3&&v[y]<mnv)mnv=v[y];
      printf("CERTIFICATE: P(s) holds with depth D=%d; M_s=max v/min v=%.3f\n",i,mx/mnv); break; }
  }
  return 0;}
