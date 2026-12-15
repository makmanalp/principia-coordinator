#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef __int128 i128;
int main(int argc,char**argv){int K=atoi(argv[1]);int U=atoi(argv[2]);long lo=1L<<K,hi=1L<<(K+1);long cnt=0;
 for(long a=lo;a<hi;a++){i128 x=-(i128)a,y=x;int ok=1;for(int u=1;u<=U;u++){if(y&1)y=(3*y+1)/2;else y/=2;if(y<x){ok=0;break;}}cnt+=ok;}
 printf("K=%d U=%d negative-start survivors %ld of %ld = %.4f\n",K,U,cnt,hi-lo,(double)cnt/(hi-lo));}
