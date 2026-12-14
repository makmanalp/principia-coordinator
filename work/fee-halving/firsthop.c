/* First-hop measure bound for a Sheet stage (caller clock = v2(modulus), ternary leaves).
   For one helper arm with base x0 and 3-adic exponent h, and one buyer label y0 + 3^g n:
   a hop word w (m steps, j odd) can serve a buyer n only if  y0 + 3^g n == T_w(x0)  mod 3^(j+h);
   that is one class of n mod 3^max(0,j+h-g) when T_w(x0) == y0 mod 3^min(g,j+h), else none.
   Slope ratio of the call: rho = 2^m * 3^-(j+h-g).
   DP over words on the residue of T_w(x0) mod 3^g, weights count*3^-j (doubles, all terms >= 0).
   Prints: m delta measure   (measure summed over all words with that (m, delta=j+h-g)).
   usage: firsthop g y0 x0 h mmax */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc,char**argv){
  int g=atoi(argv[1]); long long y0=atoll(argv[2]),x0=atoll(argv[3]); int h=atoi(argv[4]),mmax=atoi(argv[5]);
  long R=1; for(int i=0;i<g;i++) R*=3;
  long inv2=(R+1)/2;
  long *ei=malloc(R*sizeof(long)),*oi=malloc(R*sizeof(long));
  for(long r=0;r<R;r++){ ei[r]=(long)((__int128)r*inv2%R); oi[r]=(long)((__int128)((3*r+1)%R)*inv2%R); }
  int J=mmax+2;
  double *W=calloc((size_t)J*R,sizeof(double)),*N=calloc((size_t)J*R,sizeof(double));
  W[x0%R]=1.0; long yr=y0%R;
  for(int m=0;m<=mmax;m++){
    for(int j=0;j<=m;j++){
      double *row=W+(size_t)j*R; double tot=0;
      int e=j+h; long P=1; int ee=e<g?e:g; for(int i=0;i<ee;i++) P*=3;
      if(ee==g) tot=row[yr]; else for(long r=yr%P;r<R;r+=P) tot+=row[r];
      if(tot>0){ int d=j+h-g; double meas = d>=0 ? tot*pow(3.0,(double)(g-h)) : tot*pow(3.0,(double)j);
        printf("%d %d %.17g\n",m,d,meas); }
    }
    if(m==mmax) break;
    for(size_t i=0;i<(size_t)(m+2)*R;i++) N[i]=0;
    for(int j=0;j<=m;j++){ double *row=W+(size_t)j*R,*n0=N+(size_t)j*R,*n1=N+(size_t)(j+1)*R;
      for(long r=0;r<R;r++){ double v=row[r]; if(v==0) continue; n0[ei[r]]+=v; n1[oi[r]]+=v/3.0; } }
    double *t=W; W=N; N=t;
  }
  return 0; }
