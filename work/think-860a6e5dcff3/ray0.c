// Ray 0: C = 10+144k, n = 4C-1, upper arm 9C-1 = T^2(n). For C >= 196609 test forwardBand C (C^2) X for X = 9C-1 and X = C:
// follow the shortcut orbit until it visits [1, C/196609] (paid) or exceeds C^2 (unpaid) .
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static int paid(u128 x, u128 C, double *best){
  u128 cap=C*C, w=C/196609; u128 mx=x; long steps=0;
  while(1){
    if(x>cap){ return 0; }
    if(x<=w){ double r=(double)mx/(double)cap; if(r>*best)*best=r; return 1; }
    x = (x&1)? (3*x+1)/2 : x/2; if(x>mx)mx=x;
    if(++steps>1000000){ return -1; }
  }
}
int main(int argc,char**argv){
  unsigned long long K=strtoull(argv[1],0,10); long unU=0,unL=0,tot=0,odd=0; double bU=0,bL=0;
  for(unsigned long long k=1366;k<K;k++){ u128 C=10+(u128)144*k; tot++;
    int a=paid(9*C-1,C,&bU), b=paid(C,C,&bL);
    if(a!=1){unU++; printf("upper unpaid k=%llu code %d\n",k,a);} if(b!=1){unL++; printf("lower unpaid k=%llu code %d\n",k,b);} }
  printf("parents %ld (C from 196714 to < %.4g): upper unpaid %ld, lower unpaid %ld; max orbit/C^2 before payment: upper %.3e lower %.3e\n",tot,10+144.0*K,unU,unL,bU,bL);
}
