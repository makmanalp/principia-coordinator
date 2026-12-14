// Signed single-bit sum S_n = sum_{X<=x<3X} (-1)^{T^{2n} x} / x, X=(4/3)^n, in several worlds.
// Own code (Pandoro77). Exact integer trajectories (unsigned __int128); 5x+1 uses arithmetic mod 2^128,
// which is exact for the parity at time h <= 127 (T^h x mod 2 depends only on x mod 2^{h+1}).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128;
typedef long double LD;
#define NW 7
static const char *names[NW]={"3x+1","T(5)=7","3x+5","3x-1","5x+1","planted","3x+7"};
static int ispow3ge(u128 x,int J){int j=0; if(x==0) return 0; while(x%3==0){x/=3;j++;} return x==1 && j>=J;}
int main(int argc,char**argv){
  int n0=atoi(argv[1]), n1=atoi(argv[2]); int J=2;
  for(int n=n0;n<=n1;n++){
    u128 p4=1,p3=1; for(int i=0;i<n;i++){p4*=4;p3*=3;}
    unsigned long long lo=(unsigned long long)((p4+p3-1)/p3);            // ceil(X)
    unsigned long long hi=(unsigned long long)((3*p4+p3-1)/p3);          // ceil(3X), exclusive
    int h=2*n;
    LD S[NW],C[NW],H=0,Hc=0; for(int w=0;w<NW;w++){S[w]=0;C[w]=0;}
    for(unsigned long long x=lo;x<hi;x++){
      LD r=1.0L/(LD)x;
      { LD y=r-Hc; LD t=H+y; Hc=(t-H)-y; H=t; }
      int par[NW];
      for(int w=0;w<NW;w++){
        u128 v=x; int absorbed=0;
        for(int s=0;s<h;s++){
          if(w==5){ if(!absorbed && ispow3ge(v,J)) absorbed=1; if(absorbed){ v=3; continue; } }
          if(v&1){
            if(w==1 && v==5) v=7;
            else if(w==2) v=(3*v+5)>>1;
            else if(w==3) v=(3*v-1)>>1;
            else if(w==4) v=(5*v+1)>>1;
            else if(w==6) v=(3*v+7)>>1;
            else v=(3*v+1)>>1;
          } else v>>=1;
        }
        par[w]=(int)(v&1);
      }
      for(int w=0;w<NW;w++){ LD term= par[w]? -r: r; LD y=term-C[w]; LD t=S[w]+y; C[w]=(t-S[w])-y; S[w]=t; }
    }
    printf("n=%d lo=%llu hi=%llu H=%.12Lf",n,lo,hi-1,H);
    for(int w=0;w<NW;w++) printf(" | %s S=%+.9Lf S/H=%+.9Lf",names[w],S[w],S[w]/H);
    printf("\n"); fflush(stdout);
  }
  return 0;
}
