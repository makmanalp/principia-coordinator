// Gmin(r), Gmax(r) for r = 0..RM: over all unit steps s mod 6561 and all starts, number of certified classes among
// L consecutive terms of the AP; Gmin uses L = floor(2^(r-1)/9), Gmax uses L+1.  (r=0: L=0, Gmax length 1.)
// output: r Gmin Gmax fl      usage: gmm covered.txt
#include <stdio.h>
#define M 6561
#define RM 44
int main(int argc,char**argv){ static char buf[M+2]; FILE*f=fopen(argv[1],"r"); if(fread(buf,1,M,f)!=M) return 1;
 int cov[M],tot=0; for(int i=0;i<M;i++){cov[i]=buf[i]-'0';tot+=cov[i];}
 static int cs[2*M+1]; long lo[RM+1],hi[RM+1]; for(int R=0;R<=RM;R++){lo[R]=1L<<62;hi[R]=-1;}
 for(int s=1;s<M;s++){ if(s%3==0)continue; cs[0]=0; for(int t=0;t<2*M;t++) cs[t+1]=cs[t]+cov[(int)(((long)s*t)%M)];
  for(int R=0;R<=RM;R++){ long ell=R==0?0:(1L<<(R-1))/9;
   {long q=ell/M; int r=ell%M; int mn=1<<30; for(int a=0;a<M;a++){int v=cs[a+r]-cs[a]; if(v<mn)mn=v;} long v=q*tot+mn; if(v<lo[R])lo[R]=v;}
   {long e2=ell+1; long q=e2/M; int r=e2%M; int mx=-1; for(int a=0;a<M;a++){int v=cs[a+r]-cs[a]; if(v>mx)mx=v;} long v=q*tot+mx; if(v>hi[R])hi[R]=v;}
  } }
 for(int R=0;R<=RM;R++) printf("%d %ld %ld %ld\n",R,lo[R],hi[R],R==0?0:(1L<<(R-1))/9); }
