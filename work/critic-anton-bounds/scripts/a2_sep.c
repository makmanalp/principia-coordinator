// Note n-a39c4aa8e8 section 3: minimal spacing mod 1 of the points u*[3^-K]_{2^m}/2^m, |u|<R=2^(L-w-4),
// over all alpha(L-w-1) <= K <= 4L, L <= m <= 4L.  Spacing between u,u' is ||h*3^-K/2^m||, 0<h<2R.
// Prints min spacing * 2^L and the effective eps = -log2(minspacing)/L - 1, and the (K,m,h) attaining it.
// Dingus52, independent check. usage: a2_sep Lmin Lmax w
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  int Lmin=atoi(argv[1]),Lmax=atoi(argv[2]),w=atoi(argv[3]);
  double alpha=log(2)/log(3);
  for(int L=Lmin;L<=Lmax;L++){
    if(L-w-4<0) continue;
    int top=4*L; u128 mask=(top==128)?~(u128)0:(((u128)1<<top)-1);
    long R=1L<<(L-w-4); int Kmin=(int)ceil(alpha*(L-w-1)-1e-12);
    double best=1e300; int bK=0,bm=0; long bh=0; long nbelow=0; // nbelow: # (K,m,h) with spacing < 2^-L
    // inverse of 3 mod 2^top
    u128 inv3=1; for(int i=0;i<8;i++) inv3=inv3*(2-3*inv3); inv3&=mask;
    u128 invK=1; for(int k=0;k<Kmin;k++) invK=(invK*inv3)&mask;
    for(int K=Kmin;K<=4*L;K++){
      u128 y=0;
      for(long h=1;h<2*R;h++){
        y=(y+invK)&mask;
        for(int m=L;m<=top;m++){
          u128 x=(m==128)?y:(y&(((u128)1<<m)-1));
          u128 half=(u128)1<<(m-1);
          u128 dd=(x>half)?(((u128)1<<m)-x):x;   // m<=127 here since L<=31
          double dist=ldexp((double)dd,-m);
          if(dist<ldexp(1.0,-L)) nbelow++;
          if(dist<best){best=dist;bK=K;bm=m;bh=h;}
        }
      }
      invK=(invK*inv3)&mask;
    }
    double eps=-log2(best)/L-1.0;
    printf("L=%2d w=%d R=2^%d K in [%d,%d]: min spacing = 2^%.3f = 2^-L * %.5f, eps_eff=%.4f, at K=%d m=%d h=%ld; #(K,m,h) below 2^-L: %ld of %.3g; zero spacing: %s\n",
      L,w,L-w-4,Kmin,4*L,log2(best),best*ldexp(1.0,L),eps,bK,bm,bh,nbelow,(double)(4*L-Kmin+1)*(2*R-1)*(3*L+1),best==0?"YES":"no");
    fflush(stdout);
  }
  return 0;
}
