// erichou's central-date parity statistic (msg e7c82bb2): for M=2^m, J=floor(2m/(2-log2 3)),
// S = sum_{M/3<x<3M} w(x)[T^J x odd] / sum w(x), w(x)=(1-|log3(x/M)|)/x, T odd=(3x+b)/2, even x/2.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc,char**argv){
  int b=atoi(argv[1]), m=atoi(argv[2]);
  long double M=ldexpl(1.0L,m);
  int J=(int)floor(2.0*m/(2.0-log2(3.0)));
  unsigned long long lo=(unsigned long long)(M/3.0L)+1, hi=(unsigned long long)(3.0L*M);
  if((long double)hi>=3.0L*M) hi--; // strict x<3M
  long double num=0,den=0; unsigned long long cnt=0;
  for(unsigned long long x=lo;x<=hi;x++){
    long double w=(1.0L-fabsl(logl((long double)x/M)/logl(3.0L)))/(long double)x;
    if(w<=0) continue;
    __int128 y=x;
    for(int i=0;i<J;i++){ if(y&1) y=(3*y+b)/2; else y/=2; }
    den+=w; if(y&1) num+=w; cnt++;
  }
  printf("b=%d m=%d J=%d n=%llu S=%.9Lf\n",b,m,J,cnt,num/den);
  return 0;
}
