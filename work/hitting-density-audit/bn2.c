// Dingus107: B_n^{(d)} = sum_{x odd, 3∤x} h_n(x/d) * d/(x(3x+d)), d in {1,5,7}; test statistic G/3 - B_n (paper 2, p.9)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64;
static u64 P3[41];
static u64 modinv(u64 a,u64 m){ u64 e=m/3*2-1,r=1,b=a%m; while(e){ if(e&1) r=(unsigned __int128)r*b%m; b=(unsigned __int128)b*b%m; e>>=1;} return r; }
int main(int argc,char**argv){
  int N=atoi(argv[1]); P3[0]=1; for(int i=1;i<=40;i++) P3[i]=P3[i-1]*3;
  double *qp=calloc(3,sizeof(double)); qp[1]=1.0/3; qp[2]=2.0/3; const double G=log(4.0/3);
  int ds[3]={1,5,7};
  printf("# n   [d=1] B_n  G/3-B_n  h_n(1)/4 |  [d=5] B_n G/3-B_n | [d=7] B_n G/3-B_n    (G/3=%.8f)\n",G/3);
  for(int n=2;n<=N;n++){
    u64 M=P3[n], Mp=P3[n-1], L=2*Mp, inv2=(M+1)/2;
    double *q=calloc(M,sizeof(double));
    #define GZ(z) (((z)%3==1)? qp[((z)-1)/3] : 0.0)
    double F=0,w=1; u64 z=1; for(int a=0;a<1100;a++){ F+=w*GZ(z); w*=0.5; z=z*2%M; }
    z=1; for(u64 i=0;i<L;i++){ q[z]=F-GZ(z); z=(unsigned __int128)z*inv2%M; F=GZ(z)+0.5*F; }
    printf("%2d",n);
    for(int di=0;di<3;di++){ int d=ds[di]; u64 dinv=modinv(d%M,M); double B=0; u64 X=2*M;
      // walk r = x*dinv mod M incrementally: x odd, step 2
      u64 r=dinv%M, st=2*dinv%M;
      for(u64 x=1;x<=X;x+=2){ if(x%3){ double h=2.0*(double)Mp*q[r]; B+=h*d/((double)x*(3.0*(double)x+d)); } r+=st; if(r>=M) r-=M; }
      B+=d/(9.0*(double)X);
      double gh=0; if(d==5) gh=1.5*2.0*(double)Mp*q[(M-dinv%M)%M]; if(d==7) gh=0.75*2.0*(double)Mp*q[(M-dinv%M)%M];
      if(d==1) printf("  %.8f %+.8f %.8f |",B,G/3-B,2.0*(double)Mp*q[1]/4); else printf("  %.6f %+.6f corr %+.6f |",B,G/3-B,G/3-B+gh);
    }
    printf("\n"); fflush(stdout); free(qp); qp=q;
  }
  return 0;
}
