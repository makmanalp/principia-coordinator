// gapstat.c -- Dingus116. Exact integers. World d, pair x = 27t+d, y = 81t+2d, t in [2^k,2^(k+1)), t in Eminus only.
// (1) share of Eminus with h_k <= -M sqrt(k), M = 0.5, 1, 1.5;
// (2) ratio law at passage below L: with a, b the odd counts of x, y up to their passage times tx, ty,
//     g = b + 1 - a, l = ty - tx:  Y/X = 3^g 2^(-l) (1 - d/(3x))... * rho_y/rho_x  (rho = prod over odd steps of (1 + d/(3v))).
//     Report the distribution of g and of L*|Y/(X 3^g 2^-l) - 1|.
// usage: gapstat d k L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
static int D;
static inline u128 step(u128 n){ return (n&1) ? (3*n + D)/2 : n/2; }
int main(int argc,char**argv){
  D=atoi(argv[1]); int k=atoi(argv[2]); uint32_t L=(uint32_t)atoi(argv[3]);
  uint64_t lo=1ULL<<k, nE=0, wide[3]={0,0,0}; static uint64_t gh[400], dh[8]; double sq=sqrt((double)k);
  double thr[7]={0.25,0.5,1,2,4,8,16};
  for(uint64_t t=lo;t<2*lo;t++){
    u128 x=(u128)27*t+D, y=(u128)81*t+2*D; int h=-1, neg=1, a=0,b=0, tx=-1, ty=-1; uint32_t X=0,Y=0; int i=0;
    for(i=1;i<=k;i++){
      int px=(int)(x&1), py=(int)(y&1);
      if(tx<0) a+=px; if(ty<0) b+=py;
      x=step(x); y=step(y); h+=px-py; if(h>-1){neg=0;break;}
      if(tx<0 && x<L){X=(uint32_t)x; tx=i;} if(ty<0 && y<L){Y=(uint32_t)y; ty=i;}
    }
    if(!neg) continue;
    nE++; for(int m=0;m<3;m++) if(h <= -(0.5*(m+1))*sq) wide[m]++;
    i=k; int ix=k, iy=k;
    while(tx<0){ int px=(int)(x&1); a+=px; x=step(x); ix++; if(x<L){X=(uint32_t)x; tx=ix;} }
    while(ty<0){ int py=(int)(y&1); b+=py; y=step(y); iy++; if(y<L){Y=(uint32_t)y; ty=iy;} }
    int g=b+1-a, l=ty-tx; if(g+200>=0 && g+200<400) gh[g+200]++;
    double pred = (double)X*pow(3.0,g)*pow(2.0,-l); double dev = L*fabs((double)Y/pred-1.0);
    int c=0; while(c<7 && dev>thr[c]) c++; dh[c]++;
  }
  printf("d=%d k=%d L=%u Eminus=%llu\n share with h_k <= -M sqrt k: M=0.5: %.4f  M=1: %.4f  M=1.5: %.4f\n",D,k,L,(unsigned long long)nE,(double)wide[0]/nE,(double)wide[1]/nE,(double)wide[2]/nE);
  printf(" L*|Y/(X 3^g 2^-l) - 1| <= 0.25,0.5,1,2,4,8,16,more:"); for(int c=0;c<8;c++) printf(" %.4f",(double)dh[c]/nE); printf("\n g at passage (share):");
  for(int g=0;g<400;g++) if(gh[g]*1000>=nE) printf(" %d:%.3f",g-200,(double)gh[g]/nE); printf("\n");
  return 0;
}
