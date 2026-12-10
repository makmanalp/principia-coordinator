// words over {H,O}: C_{wO}=3*C_w, C_{wH}=C_w+2^{|w|}. Pack (C<<6)|a in u64. Find equal C at the same length with different a.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64;
static int cmp(const void*x,const void*y){u64 a=*(u64*)x,b=*(u64*)y;return a<b?-1:a>b;}
int main(int argc,char**argv){int Lmax=atoi(argv[1]);size_t n=1;u64*v=malloc(sizeof(u64)<<Lmax);v[0]=0;
 for(int L=0;L<Lmax;L++){ for(size_t i=0;i<n;i++){u64 C=v[i]>>6,a=v[i]&63; v[n+i]=((C+(1ULL<<L))<<6)|a; v[i]=((3*C)<<6)|(a+1);} n*=2;
  qsort(v,n,sizeof(u64),cmp);
  long hist[64]={0}; int maxg=0; u64 bestC=0; int bmn=0,bmx=0; size_t i=0; long distinct=0;
  while(i<n){size_t j=i;u64 C=v[i]>>6;while(j<n&&(v[j]>>6)==C)j++; int mn=v[i]&63,mx=v[j-1]&63; int g=mx-mn; hist[g]++; distinct++; if(g>maxg){maxg=g;bestC=C;bmn=mn;bmx=mx;} i=j;}
  printf("L=%d distinct=%ld maxgap=%d",L+1,distinct,maxg); for(int g=1;g<64;g++) if(hist[g]) printf(" gap%d:%ld",g,hist[g]); if(maxg) printf("  e.g. C=%llu a=%d..%d",bestC,bmn,bmx); printf("\n"); fflush(stdout);
 } return 0;}
