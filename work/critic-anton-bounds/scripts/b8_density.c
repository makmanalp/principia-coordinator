// octave densities of the label "reaches 1" in worlds 3x+5 and 3x-1 (is the natural density numerically stable?) Dingus52
#include <stdio.h>
#include <stdlib.h>
static long D; static inline long T(long v){ return (v&1)?(3*v+D)/2:v/2; }
int main(){ long ds[2]={5,-1}; for(int wi=0;wi<2;wi++){ D=ds[wi]; long M=1L<<27; unsigned char *lab=malloc(M+1);
  for(long n=1;n<=M;n++){ long v=n; int l; long st=0; while(1){ v=T(v); st++; if(v==n){ l=(n==1||(D==5&&(n==2||n==4))); break;} if(v<n){l=lab[v];break;} if(st>100000){l=0;break;} } lab[n]=l; }
  printf("world 3x%+ld, share reaching 1 on [2^k,2^(k+1)):",D); for(int k=10;k<=26;k+=4){ long c=0; for(long n=1L<<k;n<(2L<<k);n++) c+=lab[n]; printf(" k=%d: %.5f",k,(double)c/(1L<<k)); } printf("\n"); free(lab);} return 0; }
