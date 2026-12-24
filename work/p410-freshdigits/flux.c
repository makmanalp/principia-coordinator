/* Optimized twin of flux.py: F_k(N) = sum_{odd m<=N} (3*1_{3|m}-1) b(m/3^k)/m, toy b_int (0: const 1, 1: y=1 mod 4).
   Prints partial sums at N/16, N/4, N.  usage: flux toy k log2N */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  int toy=atoi(argv[1]), k=atoi(argv[2]), lg=atoi(argv[3]);
  uint64_t pw[40]; pw[0]=1; for(int i=1;i<40;i++) pw[i]=pw[i-1]*3;
  uint64_t N=1ull<<lg; long double s=0, s16=0, s4=0;
  for(uint64_t m=1;m<=N;m+=2){
    uint64_t n=m; int j=k; double prod=1.0;
    for(;;){
      while(j>0 && n%3==0){ n/=3; j--; }
      if(j==0){ if(toy==1 && n%4!=1) prod=0; break; }
      uint64_t t=n+pw[j-1]; prod*=(double)n/(double)t; t>>=__builtin_ctzll(t); n=t; j--;
    }
    long double v=(long double)prod/(long double)m;
    if(m%3==0) s+=2*v; else s-=v;
    if(m+2>N/16 && m<=N/16) s16=s;
    if(m+2>N/4 && m<=N/4) s4=s;
  }
  printf("toy=%d k=%d log2N=%d F(N/16)=%.6Lf F(N/4)=%.6Lf F(N)=%.6Lf\n",toy,k,lg,s16,s4,s);
  return 0;
}
