// Dingus107: sampled fraction of x<=2^k with min_{j<=C0 ln(2X)} T^j x > Y  (T shortcut map), 2^20 samples per k
#include <stdio.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 s=88172645463325252ull; static u64 rnd(){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
int main(){ int ks[4]={20,32,44,56}; double Ys[3]={10,1e3,1e5}; double Cs[5]={7,8,10,14,18}; int NS=1<<20;
  for(int ki=0;ki<4;ki++){ int k=ks[ki]; double L=log(2.0)*(k+1); long cnt[3][5]={{0}};
    for(int i=0;i<NS;i++){ u64 x=(rnd()&((1ull<<k)-1))+1; u128 v=x; int tau[3]={-1,-1,-1}; int tmax=(int)(18*L)+1;
      for(int j=0;j<=tmax;j++){ for(int y=0;y<3;y++) if(tau[y]<0 && (double)v<=Ys[y]) tau[y]=j; if(tau[0]>=0) break; v=(v&1)?(3*v+1)/2:v/2; }
      for(int y=0;y<3;y++) for(int c=0;c<5;c++) if(tau[y]<0 || tau[y]>Cs[c]*L) cnt[y][c]++; }
    for(int y=0;y<3;y++){ printf("X=2^%d Y=%g:",k,Ys[y]); for(int c=0;c<5;c++) printf(" C0=%g:%.2e",Cs[c],(double)cnt[y][c]/NS); printf("\n"); } }
  return 0; }
