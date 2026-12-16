// Sorbet112: basin census of 3x+q (T_q(x)=x/2 | (3x+q)/2) for starts 1..2^lb by cycle minimum. usage: basin q lb [oddonly]
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){ long q=atol(v[1]); int lb=atoi(v[2]); int oddonly=c>3; unsigned long long N=1ULL<<lb;
  long mins[64]; unsigned long long cn[64]; int nm=0; unsigned long long tot=0, diverge=0;
  for(unsigned long long x0=1;x0<=N;x0+=oddonly?2:1){ long long x=x0; int st=0;
    while(x>4096&&st<1000000){ x=(x&1)?(3*x+q)/2:x/2; st++; }
    if(x>4096){diverge++; continue;}
    for(int i=0;i<5000;i++) x=(x&1)?(3*x+q)/2:x/2;
    long long m=x; for(int i=0;i<2000;i++){ x=(x&1)?(3*x+q)/2:x/2; if(x<m)m=x; }
    int k; for(k=0;k<nm;k++) if(mins[k]==m) break;
    if(k==nm){ if(nm<64){mins[nm]=m;cn[nm]=0;nm++;} else continue; }
    cn[k]++; tot++; }
  printf("q=%ld starts<=2^%d (%s) counted=%llu undecided=%llu\n",q,lb,oddonly?"odd":"all",tot,diverge);
  for(int k=0;k<nm;k++) printf("  cycle min=%ld density=%.5f\n",mins[k],(double)cn[k]/tot);
}
