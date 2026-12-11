// G(R,e): min over starts a0 of #covered among a0 + s*t, t<ell=floor(2^(R-1)/9), s = 2^e mod 6561, e = 0..4373.
// output lines: R e G      usage: gstep covered.txt > gstep.txt
#include <stdio.h>
#define M 6561
int main(int argc,char**argv){ static char buf[M+2]; FILE*f=fopen(argv[1],"r"); fread(buf,1,M,f);
 int cov[M],tot=0; for(int i=0;i<M;i++){cov[i]=buf[i]-'0';tot+=cov[i];}
 static int cs[2*M+1]; long s=1;
 for(int e=0;e<4374;e++){ cs[0]=0; for(int t=0;t<2*M;t++) cs[t+1]=cs[t]+cov[(int)((s*t)%M)];
  for(int R=5;R<=20;R++){ long ell=(1L<<(R-1))/9; long q=ell/M; int r=ell%M; int mn=0; if(r){mn=1<<30; for(int a=0;a<M;a++){int v=cs[a+r]-cs[a]; if(v<mn)mn=v;}}
   printf("%d %d %ld\n",R,e,q*tot+mn);} s=(s*2)%M; } }
