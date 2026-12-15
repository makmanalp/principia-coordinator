// Normalised atoms of the q-tilted Syracuse law (own code, Dingus109):
// h_0=1, h_l(y)=sum_{a allowed at y, a<=AMAX} 3 p_q(a) h_{l-1}(R_a(y)), i.e. h_l(y)=sum over valid length-l words of W_q(w).
// h_l depends on y mod 3^(l+1); mean over units is 1 (up to the AMAX truncation). Prints min and max over units.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
int main(int argc,char**argv){ double q=atof(argv[1]); int LMAX=atoi(argv[2]); int AMAX=argc>3?atoi(argv[3]):90;
  double wt[200]; for(int a=1;a<=AMAX;a++) wt[a]=3*(1-q)*pow(q,a-1);
  printf("q=%g\n  l        units      min h_l  argmin      max h_l     mean   ln(min)/l  frac(h<0.1)\n",q);
  int64_t Mp=3; double*vp=malloc(3*sizeof(double)); vp[0]=vp[1]=vp[2]=1.0;
  for(int i=1;i<=LMAX;i++){ int64_t M=Mp*3; double*v=malloc(M*sizeof(double)); double mn=1e300,mx=0,sum=0; int64_t nu=0,arg=0,low=0;
    for(int64_t y=0;y<M;y++){ if(y%3==0){v[y]=0;continue;} double acc=0; int64_t t=y;
      for(int a=1;a<=AMAX;a++){ t=(2*t)%M; int r=t%9; if(r==4||r==7) acc+=wt[a]*vp[(t-1)/3]; }
      v[y]=acc; if(acc<mn){mn=acc;arg=y;} if(acc>mx)mx=acc; sum+=acc; nu++; if(acc<0.1)low++; }
    printf("%3d %12lld %12.6f %10lld %12.3f %8.5f %10.5f %10.6f\n",i,(long long)nu,mn,(long long)arg,mx,sum/nu,log(mn)/i,(double)low/nu); fflush(stdout);
    free(vp); vp=v; Mp=M; }
  return 0;}
