/* first-visit rows N_d(y,n,2n): odd x<=X prime to 3 (and not divisible by |d|>1... kept all units)
   whose T_d orbit first visits y at step A=2n with n odd steps. Usage: rows d y X */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int c, char**v){ long d=atol(v[1]); __int128 y=atol(v[2]); long X=atol(v[3]);
  static long cnt[400]={0};
  for(long x0=1;x0<=X;x0+=2){ if(x0%3==0) continue; __int128 x=x0; int s=0,h=0;
    while(x!=y && s<200){ if(x&1){x=(3*x+d)/2;h++;} else x/=2; s++; if(x<=0) break; }
    if(x==y && s==2*h && h<400) cnt[h]++; }
  double M; for(int n=1;n<400;n++){ M=(double)y*pow(4.0/3.0,n); if(M>X) break; if(cnt[n]) printf("n=%d N=%ld M=%.0f N/M=%.5f rate=%.4f\n",n,cnt[n],M,cnt[n]/M,log((double)cnt[n])/n);} return 0;}
