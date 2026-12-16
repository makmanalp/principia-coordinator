// Cone sums at root v: C_m(v)=sum 1/x_w, K_m(v)=sum A_m=3^m 2^-d_m over inverse words with 4 d_i >= 7 i.
// Prune nodes with 1/x < eps. Also record clock law C_{16}(s).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128;
#define MM 32
double C[MM+1],K[MM+1],Cs[MM+1][200]; double eps; long nodes=0; int v0;
void dfs(u128 x,int i,int d){
  double w=1.0/(double)x; C[i]+=w; K[i]+=pow(3.0,i)*ldexp(1.0,-d); if(d<200) Cs[i][d]+=w; nodes++;
  if(i==MM) return; int r=(int)(x%3); if(r==0) return;
  int e0 = (r==1)?2:1; // 2^e x == 1 mod 3: x==1 -> e even; x==2 -> e odd
  for(int e=e0;;e+=2){
    if(4*(d+e)<7*(i+1)) continue;
    if(e>100) break;
    u128 y=(((u128)x)<<e); y=(y-1)/3;
    if(1.0/(double)y<eps*pow(0.75,i+1)/v0) break;
    dfs(y,i+1,d+e);
  }
}
int main(int argc,char**argv){
  int v=atoi(argv[1]); eps=atof(argv[2]); v0=v;
  dfs((u128)v,0,0);
  printf("v=%d eps=%g nodes=%ld\n",v,eps,nodes);
  for(int m=0;m<=MM;m++) printf("m=%2d C_m=%.7f vC_m=%.6f K_m=%.6f\n",m,C[m],v*C[m],K[m]);
  return 0;
}
