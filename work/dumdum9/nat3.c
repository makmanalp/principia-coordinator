#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static inline u128 T(u128 n){return (n&1)?(3*n+1)/2:n/2;}
static int live(unsigned long long h){
  if((46+162*h)%64==0) return 0; if((56+216*h)%128==0) return 0;
  if(h==0) return 1;
  unsigned long long v=864*h-32; // 3*parent-278
  for(int g=0;g<20;g++){ unsigned long long p=1ULL<<(2*(g+11)); if(v%p) break; unsigned long long w=v/p; unsigned long long t=1; for(int i=0;i<g+8;i++) t=(t*3)%32; if((t*(w%32))%32==19) return 0; }
  return 1; }
int main(int argc,char**argv){
  unsigned long long N=strtoull(argv[1],0,10);
  unsigned long long L7=0,N7=0,T7=0,LE=0,NE=0,TE=0,LA=0,NA=0; u128 mx=0; int pr7=0,prE=0;
  for(unsigned long long h=0;h<N;h++){
    if(!live(h)) continue;
    u128 a=82+288*(u128)h, b=9*a-1; int merged=0,triv=0;
    while(1){ if(a==b){merged=1; triv=(a<=2); break;} if(a<=2&&b<=2)break; a=T(a); b=T(b); if(b>mx)mx=b; if(a>mx)mx=a; }
    LA++; if(!merged)NA++;
    if(h%8==7){L7++; if(!merged){N7++; if(pr7<8){printf("comp5 never h=%llu\n",h);pr7++;}} if(triv)T7++;}
    if(h%2==0){LE++; if(!merged){NE++; if(prE<8){printf("even never h=%llu\n",h);prE++;}} if(triv)TE++;}
  }
  printf("N=%llu live=%llu never=%llu | comp5 live=%llu never=%llu trivphase=%llu | even live=%llu never=%llu trivphase=%llu | maxbits<=%d\n",N,LA,NA,L7,N7,T7,LE,NE,TE,(int)(mx>>64?64+64-__builtin_clzll((unsigned long long)(mx>>64)):64-__builtin_clzll((unsigned long long)mx)));
  return 0;}
