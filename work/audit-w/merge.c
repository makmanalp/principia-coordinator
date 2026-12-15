// merge.c -- Dingus114, audit of W (7) = HE (13). Own code, exact integers.
// World d: T_d(y) = y/2 (y even), (3y+d)/2 (y odd).  Arms A0 = x, B0 = 3^h x + u.
// tau = first i>=0 with (#odd steps of B) - (#odd steps of A) + h == 0 and A_i == B_i.
// Enumerates every x in [0, 2^t): {tau > i} depends only on x mod 2^i (affine identity at equal slopes),
// so tail[i] = #{x < 2^t : tau > i} / 2^t is the exact Haar probability for i <= t.
// usage: merge d h u t      prints i, Pr(tau>i), Pr*sqrt(1+i)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 I;
int main(int argc,char**argv){
  int d=atoi(argv[1]); int h=atoi(argv[2]); long long u=atoll(argv[3]); int t=atoi(argv[4]);
  static unsigned long long hist[80]; // hist[i] = #x with tau == i (i<=t), hist[t+1] = tau>t
  I p3=1; for(int i=0;i<h;i++) p3*=3;
  unsigned long long N=1ULL<<t;
  for(unsigned long long x=0;x<N;x++){
    I A=(I)x, B=p3*(I)x+(I)u; int H=h; int tau=t+1;
    for(int i=0;i<=t;i++){
      if(H==0 && A==B){tau=i;break;}
      if(i==t)break;
      int pa=(int)(A&1), pb=(int)(B&1);
      A = pa ? (3*A+d)/2 : A/2;
      B = pb ? (3*B+d)/2 : B/2;
      H += pb-pa;
    }
    hist[tau]++;
  }
  unsigned long long rem=N; 
  double norm=1.0+h+sqrt(log(2.0+fabs((double)u)/pow(3.0,h)));
  printf("# world 3x%+d  h=%d u=%lld t=%d  norm=1+h+sqrt(ln(2+|u|/3^h))=%.4f\n",d,h,u,t,norm);
  double mx=0;
  for(int i=0;i<=t;i++){ rem-=hist[i]; double pr=(double)rem/(double)N; double r=pr*sqrt(1.0+i); if(r/norm>mx)mx=r/norm;
    if(i%4==0||i==t) printf("i=%2d  unmerged=%llu  Pr=%.6f  Pr*sqrt(1+i)=%.4f  /norm=%.4f\n",i,rem,pr,r,r/norm); }
  printf("MAX over i<=t of Pr*sqrt(1+i)/norm = %.4f\n",mx);
  return 0;
}
