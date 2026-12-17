#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){unsigned long N=strtoul(v[1],0,10);int best=0;unsigned long bn=0;int bk=0;
for(unsigned long s=3;s<=N;s+=2){unsigned __int128 n=s;int occ[130]={0};
 while(n!=1){ if(n&1){int k=127-__builtin_clzll((unsigned long)(n>>64))-64; if(!(n>>64)) k=63-__builtin_clzll((unsigned long)n); else k=127-__builtin_clzll((unsigned long)(n>>64)); if(++occ[k]>best && k>=8){best=occ[k];bn=s;bk=k;} n=(3*n+1)/2;} else n/=2; }
}
printf("N=%lu max occ(k) k>=8: %d at start %lu shell k=%d\n",N,best,bn,bk);}
