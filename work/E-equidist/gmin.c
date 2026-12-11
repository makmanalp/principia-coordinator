// G(R): guaranteed number of covered classes hit by ANY arithmetic progression a0 + s*t (s unit mod 3^8),
// t = 0..ell-1, ell = floor(2^(R-1)/9). Row-zero members n = 39+576a of a block n0 + 2^m u (2^(R-1) <= u < 2^R)
// form such a progression in a (step 2^(m-6) mod 6561) with at least ell terms. Exact integers. usage: gmin covered.txt
#include <stdio.h>
#include <stdlib.h>
#define M 6561
int main(int argc,char**argv){ static char buf[M+2]; FILE*f=fopen(argv[1],"r"); fread(buf,1,M,f);
 int cov[M],tot=0; for(int i=0;i<M;i++){cov[i]=buf[i]-'0';tot+=cov[i];}
 static int cs[2*M+1]; long best[32]; for(int R=0;R<32;R++)best[R]=1L<<60;
 for(int s=1;s<M;s++){ if(s%3==0)continue; cs[0]=0; for(int t=0;t<2*M;t++) cs[t+1]=cs[t]+cov[(int)(((long)s*t)%M)];
  for(int R=4;R<=22;R++){ long ell=(1L<<(R-1))/9; long q=ell/M; int r=ell%M; int mn=0; if(r){mn=1<<30; for(int a=0;a<M;a++){int v=cs[a+r]-cs[a]; if(v<mn)mn=v;}}
   long v=q*tot+mn; if(v<best[R])best[R]=v; } }
 for(int R=4;R<=22;R++){ long ub=((1L<<(R-1))+8)/9; printf("%d %ld %ld %.4f\n",R,best[R],ub,(double)best[R]/ub);} }
