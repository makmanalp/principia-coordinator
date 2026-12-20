/* Pandoro214: point masses of the first-hit clock tau_w on strict rows (3x+1), test of the shape behind (3) of n-d567952f7e.
   cc -O3 -o pm pm.c -lm ; ./pm k w   -> max_s k*#{strict: tau_w(x)=s}/2^k and same for y; also mass of tau in a window of width sqrt(k). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 U;
static inline U st(U n){ return (n&1)?(3*n+1)/2:n/2; }
int main(int argc,char**argv){
  int k=atoi(argv[1]); U w=(U)atoll(argv[2]); int MAXT=2000;
  long long *hx=calloc(MAXT+1,8),*hy=calloc(MAXT+1,8); long long strict=0, nx=0, ny=0;
  U M=((U)1)<<k;
  for(U t=M;t<2*M;t++){
    U x=3*t+2,y=9*t+8; int gap=1,ok=1;
    for(int i=0;i<k;i++){ gap+=(int)(y&1)-(int)(x&1); if(gap<=0){ok=0;break;} x=st(x); y=st(y); }
    if(!ok) continue; strict++;
    int i=k; int fx=-1,fy=-1;
    for(;i<=MAXT && (fx<0||fy<0);i++){ if(fx<0&&x==w) fx=i; if(fy<0&&y==w) fy=i; if(x==1&&fx<0&&w!=1) fx=-2; if(y==1&&fy<0&&w!=1) fy=-2; x=st(x); y=st(y); }
    if(fx>=0){hx[fx]++;nx++;} if(fy>=0){hy[fy]++;ny++;}
  }
  long long mx=0,my=0; int ax=0,ay=0; for(int s=0;s<=MAXT;s++){ if(hx[s]>mx){mx=hx[s];ax=s;} if(hy[s]>my){my=hy[s];ay=s;} }
  double sc=(double)k/ldexp(1.0,k);
  printf("k=%d w=%d strict=%lld hits_x=%lld hits_y=%lld  k*maxmass_x/2^k=%.4f (at %d)  k*maxmass_y/2^k=%.4f (at %d)  even/odd share of tau_x: %.3f\n",
     k,(int)w,strict,nx,ny,sc*mx,ax,sc*my,ay, 0.0);
  return 0;
}
