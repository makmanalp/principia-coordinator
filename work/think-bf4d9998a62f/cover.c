// covered fraction of the cylinder A=5 mod 8 (w1 starts HHO) by coincidence receivers with gap>=K at word length L.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64;
static int cmp(const void*x,const void*y){u64 a=*(u64*)x,b=*(u64*)y;return a<b?-1:a>b;}
int main(int argc,char**argv){int Lmax=atoi(argv[1]),K=atoi(argv[2]);size_t n=1;u64*v=malloc(sizeof(u64)<<Lmax);if(!v)return 1;v[0]=0;
 for(int L=0;L<Lmax;L++){ for(size_t i=0;i<n;i++){u64 C=v[i]>>7,f=(v[i]>>6)&1,a=v[i]&63; u64 fh=f,fo=f;
    if(L<2){fh=1;fo=0;} if(L==0){fh=1;fo=0;} if(L==2){fo=f;fh=0;}
    if(L<3 && !f && L>0){fh=0;fo=0;}
    v[n+i]=((C+(1ULL<<L))<<7)|(fh<<6)|a; v[i]=((3*C)<<7)|(fo<<6)|(a+1);} n*=2;
  qsort(v,n,sizeof(u64),cmp);
  long cov=0,tot=0; size_t i=0;
  while(i<n){size_t j=i;u64 C=v[i]>>7;int mx=0;while(j<n&&(v[j]>>7)==C){int a=v[j]&63;if(a>mx)mx=a;j++;}
    for(size_t t=i;t<j;t++){ if((v[t]>>6)&1){tot++; if((int)(v[t]&63)+K<=mx)cov++;} } i=j;}
  if(L+1>=3) printf("L=%d profile words=%ld covered=%ld fraction=%.6e\n",L+1,tot,cov,(double)cov/tot); fflush(stdout);
 } return 0;}
