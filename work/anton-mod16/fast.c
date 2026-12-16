// Sorbet112: fast single pass for anton's mod-16 two-clock score (n-03f90ebe3e).
// R_q(y) = (3y + q*2^{v2(y)})/4 (half-integer -> cemetery). For every odd x <= Y_NMAX, iterate R_q; at step k (y_k)
// with n=k+2 and x<=Y_n add 1/x to W[n][side][y_k mod 16] (side 0: x<=X_n, side 1: X_n<x<=Y_n).
// H_n: x with exactly n-1 successful steps (Catalan list, tau(x)=n), x<=Y_n.  usage: fast q NMAX [part nparts]
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#define MAXN 70
typedef long double ld;
int main(int argc,char**argv){
  long q=atol(argv[1]); int NMAX=atoi(argv[2]);
  int part=argc>3?atoi(argv[3]):0, np=argc>4?atoi(argv[4]):1;
  static ld W[MAXN][2][16]; static uint64_t CNT[MAXN][2][16]; static ld H[MAXN][2]; static uint64_t HC[MAXN][2]; static ld E[MAXN][2]; static uint64_t EC[MAXN][2];
  uint64_t Yn[MAXN]; ld Xn[MAXN];
  for(int n=1;n<=NMAX;n++){ Xn[n]=powl(4.0L/3.0L,n); Yn[n]=(uint64_t)floorl(Xn[n]*powl(2.0L,powl((ld)n,2.0L/3.0L))); }
  uint64_t YM=Yn[NMAX]; uint64_t y[MAXN+2];
  uint64_t blk=((YM/2)/np)+1; uint64_t lo=1+2*blk*part, hi=lo+2*blk; if(hi>YM+1) hi=YM+1;
  for(uint64_t x=lo;x<hi;x+=2){
    int L=0; uint64_t c=x; y[0]=x;
    while(L<NMAX){
      uint64_t v=c&(~c+1);
      uint64_t z=3*c+(q>0?(uint64_t)q*v:0); if(q<0) z=3*c-(uint64_t)(-q)*v;
      if(z&3) break;
      c=z>>2; L++; y[L]=c;
    }
    ld inv=1.0L/(ld)x;
    // accumulate k=0..L, n=k+2
    for(int k=0;k<=L;k++){ int n=k+2; if(n>NMAX) break; if(n<3) continue; if(x>Yn[n]) continue;
      int s=((ld)x>Xn[n]); int r=y[k]&15; W[n][s][r]+=inv; CNT[n][s][r]++;
      { uint64_t yy=y[k]; int a=__builtin_ctzll(yy); if(a<=1){ uint64_t u=yy>>a; long long zz=3*(long long)u+q; if(zz>0 && __builtin_ctzll((uint64_t)zz)>=3-a){ E[n][s]+=inv; EC[n][s]++; } } } }
    // H: exactly L successes, n=L+1
    { int n=L+1; if(n>=3&&n<=NMAX&&x<=Yn[n]&&L<NMAX){ int s=((ld)x>Xn[n]); H[n][s]+=inv; HC[n][s]++; } }
  }
  for(int n=3;n<=NMAX;n++){
    printf("N %d %llu",n,(unsigned long long)Yn[n]);
    for(int s=0;s<2;s++){ printf(" | H %.18Le %llu",H[n][s],(unsigned long long)HC[n][s]); }
    for(int s=0;s<2;s++){ printf(" | E %.18Le %llu",E[n][s],(unsigned long long)EC[n][s]); }
    printf("\nW");
    for(int s=0;s<2;s++) for(int r=0;r<16;r++) printf(" %.18Le %llu",W[n][s][r],(unsigned long long)CNT[n][s][r]);
    printf("\n");
  }
  return 0;
}
