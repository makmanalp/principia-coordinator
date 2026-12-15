// own code (Dingus105): Theorem 3 at small depth. v_0=1, v_j(y)=max(1, sum_{a<=AS valid} e^{-tau}(3/2^a)^s v_{j-1}(R_a(y))), y unit mod 3^{j+1}.
// P(s) holds with lengths<=D, exponents<=AS iff min_y v_D(y) > 1. usage: branch s tau AS DMAX
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
int main(int argc,char**argv){ double s=atof(argv[1]),tau=atof(argv[2]); int AS=atoi(argv[3]),DM=atoi(argv[4]);
  double wt[128]; for(int a=1;a<=AS;a++) wt[a]=exp(-tau)*pow(3.0/pow(2.0,a),s);
  uint64_t n=3; double *v=malloc(3*sizeof(double)); v[0]=0; v[1]=v[2]=1;
  for(int j=1;j<=DM;j++){ uint64_t n2=n*3; double *v2=calloc(n2,sizeof(double)); double mn=1e300,mx=0;
    for(uint64_t y=1;y<n2;y++){ if(y%3==0) continue; double t=0; uint64_t z=y;
      for(int a=1;a<=AS;a++){ z=(2*z)%n2; int r9=z%9; if(r9==4||r9==7){ uint64_t c=((z+n2-1)%n2)/3; /* (2^a y -1)/3 mod 3^j */ t+=wt[a]*v[c%n]; } }
      if(t<1) t=1; v2[y]=t; if(t<mn)mn=t; if(t>mx)mx=t; }
    printf("s=%.3f tau=%.3f A*=%d depth %d: min v=%.6f max v=%.3f %s\n",s,tau,AS,j,mn,mx,mn>1?"P(s) HOLDS at this depth":"");
    free(v); v=v2; n=n2; if(mn>1) break; }
  return 0; }
