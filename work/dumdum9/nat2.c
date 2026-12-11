// For h<N: B=82+288h, lockstep T on B and 9B-1. Merged iff equal at some common clock.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static inline u128 T(u128 n){return (n&1)?(3*n+1)/2:n/2;}
int main(int argc,char**argv){
  unsigned long long N=strtoull(argv[1],0,10); int mode=argc>2?atoi(argv[2]):0;
  unsigned long long triv=0, never=0, nev7=0, nevE=0, n7=0,nE=0; unsigned long long hist[64]={0};
  unsigned long long cps[]={1000,10000,100000,1000000,10000000,100000000,1000000000ULL}; int ci=0;
  int printed=0; long maxt=0;
  for(unsigned long long h=0;h<N;h++){
    u128 a=82+288*(u128)h, b=9*a-1; long t=0; int merged=0;
    while(1){ if(a==b){merged=1; if(a<=2)triv++; break;} if(a<=2&&b<=2)break; a=T(a); b=T(b); t++; }
    if(h%8==7)n7++; if(h%2==0)nE++;
    if(!merged){never++; if(h%8==7)nev7++; if(h%2==0)nevE++; if(printed<40){printf("never h=%llu\n",h);printed++;}}
    else { if(t>maxt)maxt=t; int b2=0; long tt=t; while(tt>1){tt>>=1;b2++;} hist[b2]++; }
    if(h+1==cps[ci]){ printf("triv=%llu N=%llu never=%llu (%.6f) comp5 %llu/%llu own-even %llu/%llu maxmergeclock=%ld\n",triv,h+1,never,(double)never/(h+1),nev7,n7,nevE,nE,maxt); fflush(stdout); ci++; }
  }
  printf("merge clock histogram (t in [2^b,2^(b+1))):\n"); for(int i=0;i<12;i++)printf(" b=%d %llu\n",i,hist[i]);
  return 0;}
