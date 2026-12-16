// Cone sums at root v: C_m(v)=sum 1/x_w, K_m(v)=sum A_m=3^m 2^-d_m over inverse words with 4 d_i >= 7 i.
// Prune nodes with 1/x < eps. Also record clock law C_{16}(s).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128;
#define MM 32
double CQ[MM+1]; double Q[6000];
double C[MM+1],K[MM+1],Cs[MM+1][200]; double eps; long nodes=0; int v0;
void dfs(u128 x,int i,int d){
  double w=1.0/(double)x; C[i]+=w; { int T=4*d-7*i; CQ[i]+= w*(T<6000?Q[T]:1.0); } K[i]+=pow(3.0,i)*ldexp(1.0,-d); if(d<200) Cs[i][d]+=w; nodes++;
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
  { static double Qn[6000]; for(int T=0;T<6000;T++) Q[T]=1.0;
    for(int it=0;it<4000;it++){ for(int T=0;T<6000;T++){ double s=0; for(int e=1;e<60;e++){ int U=T+4*e-7; if(U<0) continue; s+=ldexp(1.0,-e)*(U<6000?Q[U]:1.0);} Qn[T]=s;} for(int T=0;T<6000;T++) Q[T]=Qn[T]; }
    printf("Q(0..8)=%.4f %.4f %.4f %.4f %.4f %.4f %.4f %.4f %.4f\n",Q[0],Q[1],Q[2],Q[3],Q[4],Q[5],Q[6],Q[7],Q[8]); }
  dfs((u128)v,0,0);
  printf("v=%d eps=%g nodes=%ld\n",v,eps,nodes);
  for(int m=0;m<=MM;m++) printf("m=%2d C_m=%.6f CQ_m=%.6f vCQ=%.5f\n",m,C[m],CQ[m],v*CQ[m]);
  return 0;
}
