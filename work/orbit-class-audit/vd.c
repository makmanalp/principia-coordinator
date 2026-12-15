// own: worst-case optimal-stopping value. G_0=1, G_r(y)=max(1, sum_a (3/2^a)^t G_{r-1}(R_a y)) on residues mod 3^(r+1);
// V_D(y)=sum_a (3/2^a)^t G_{D-1}(R_a y). P(t) holds with depth D iff min over unit residues mod 3^(D+1) of V_D > 1.
// ./vd Dmax : for each D bisect the largest t with min V_D > 1
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static double minV(double t,int D){
  double co[19]; for(int a=1;a<=18;a++) co[a]=pow(3.0/pow(2.0,a),t);
  uint64_t m=3; double*h=malloc(3*8); h[0]=0;h[1]=1;h[2]=1; double mn=0;
  for(int r=1;r<=D;r++){ uint64_t m2=3*m; double*g=malloc(m2*8); mn=1e300;
    for(uint64_t y=0;y<m2;y++){ g[y]=0; if(y%3==0)continue; uint64_t x=y; double acc=0;
      for(int a=1;a<=18;a++){ x=(2*x)%m2; uint64_t q=x%9; if(q==4||q==7) acc+=co[a]*h[((x-1)/3)%m]; }
      if(acc<mn)mn=acc; g[y]=acc>1?acc:1; }
    free(h);h=g;m=m2; }
  free(h); return mn; }
int main(int argc,char**argv){ int Dmax=atoi(argv[1]);
  for(int D=1;D<=Dmax;D++){ double lo=0.0,hi=1.0; for(int i=0;i<(D>12?14:22);i++){ double mid=(lo+hi)/2; if(minV(mid,D)>1) lo=mid; else hi=mid; }
    printf("D=%2d  sup t with min V_D>1: %.5f   (minV at 0.84: %.5f, at 0.9: %.5f)\n",D,lo,minV(0.84,D),minV(0.9,D)); fflush(stdout);} }
