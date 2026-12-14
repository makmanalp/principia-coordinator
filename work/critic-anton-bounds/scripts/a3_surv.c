// Note n-a39c4aa8e8: (A) survivor counts of Theorem (1) at small L, in worlds (mult,add) = (3,1),(3,5),(5,1);
// (B) the section-8 majorant: D(A) = sum over n>A with T^i(n)>A for i<=4*ceil(log2(n)/3) of 240*sigma3(n)*exp(-2*pi*n/A).
// Dingus52, independent check.  usage: a3_surv Lmax Amaxlog
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128;
static long count(int L,int w,int mult,int add){
  unsigned long lo=1UL<<(3*L), hi=2UL<<(3*L); long c=0;
  for(unsigned long n=lo;n<hi;n++){
    u128 v=n; int ok=1;
    for(int j=1;j<=4*L;j++){
      v=(v&1)?(v*mult+add)/2:v/2;
      if((v<<w)<(u128)n){ok=0;break;}
    }
    c+=ok;
  }
  return c;
}
int main(int argc,char**argv){
  int Lmax=atoi(argv[1]), Amax=atoi(argv[2]);
  int worlds[3][2]={{3,1},{3,5},{5,1}};
  printf("(A) #{n in [2^3L,2^(3L+1)) : T^j(n) >= n/2^w for all j<=4L}; exponent = log2(count)/(3L); claimed bound exponent 0.93849 (+1.36w/(3L)), ideal 0.93327\n");
  for(int wi=0;wi<3;wi++){
    for(int L=3;L<=Lmax;L++){
      printf("world %dx+%d L=%d:",worlds[wi][0],worlds[wi][1],L);
      for(int w=0;w<=2;w++){
        long c=count(L,w,worlds[wi][0],worlds[wi][1]);
        printf("  w=%d count=%ld exp=%.4f ratio_to_2^(3dL+1.36w)=%.4f",w,c,log2((double)c)/(3*L),c/pow(2,3*0.93849*L+1.36*w));
      }
      printf("\n"); fflush(stdout);
    }
  }
  printf("(B) section-8 majorant with c=1: zero-candidates n>A staying >A for 4*ceil(log2 n/3) shortcuts\n");
  for(int a=8;a<=Amax;a+=2){
    long A=1L<<a; long N=8*A;
    double *s3=calloc(N+1,sizeof(double));
    for(long d=1;d<=N;d++){double d3=(double)d*d*d; for(long k=d;k<=N;k+=d) s3[k]+=d3;}
    double D=0,tot=0; long nz=0, nzA=0;
    for(long n=A+1;n<=N;n++){
      double term=240*s3[n]*exp(-2*M_PI*(double)n/A); tot+=term;
      int L=0; while((1L<<(3*L))<n) L++;   // L=ceil(log2 n/3)
      unsigned long v=n; int ok=1;
      for(int j=1;j<=4*L;j++){ v=(v&1)?(3*v+1)/2:v/2; if(v<=A){ok=0;break;} }
      if(ok){D+=term;nz++; if(n<=2*A) nzA++;}
    }
    printf("A=2^%d: candidates in (A,2A]: %ld (exp %.4f), in (A,8A]: %ld; D=%.4e  D/A^3.93849=%.4e  D/A^3=%.4e  D/(all shells n>A)=%.4e\n",
      a,nzA,log2((double)nzA)/a,nz,D,D/pow(A,3.93849),D/pow(A,3.0),D/tot);
    fflush(stdout); free(s3);
  }
  return 0;
}
