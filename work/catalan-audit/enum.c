// Full enumeration of the Catalan list for one n (own code): DFS over ballot words, residue built bit by bit.
// State: x mod 2^m with parity prefix p, y=T^m(x), pw=3^{#ones}. Appending bit b: if parity(y)!=b then x+=2^m, y+=pw.
// Prints total scaled mass and the profile of mass per unit t=log2(x/X_n), as a ratio to the flat prediction rho*ln2, rho=Cat(n-1)/4^n.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
int n; double lX; double bins[3][200]; long cnt=0; double tot[3]; u64 MOD;
static void leaf(u64 x){
  cnt++;
  u64 v[3]; v[0]=x; v[1]=(u64)(((u128)5*x)%MOD); v[2]=MOD-x;
  for(int q=0;q<3;q++){ double l=log2((double)v[q])-lX; int b=(int)floor(l)+20; if(b<0)b=0; if(b>199)b=199; bins[q][b]+=1.0/(double)v[q]; tot[q]+=1.0/(double)v[q]; }
}
static void rec(int m,u64 x,u128 y,u128 pw,int z,int o){
  // m bits placed so far (1 + z zeros + o ones of w)
  if(z==n-1 && o==n-1){ // final bit 1
    if(!(y&1)) { x+=(u64)1<<m; y+=pw; }
    leaf(x); return; }
  for(int b=0;b<2;b++){
    if(b==0 && z>=n-1) continue;
    if(b==1 && o>=z) continue;
    u64 x2=x; u128 y2=y, pw2=pw;
    if((int)(y2&1)!=b){ x2+=(u64)1<<m; y2+=pw; }
    if(b){ y2=(3*y2+1)/2; pw2=3*pw; } else y2/=2;
    rec(m+1,x2,y2,pw2,z+(b==0),o+(b==1));
  }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); MOD=(u64)1<<(2*n); lX=n*log2(4.0/3.0);
  rec(1,1,2,3,0,0);   // first bit 1: x=1 mod 2, y=T(1)=2, pw=3
  double rho=1; for(int i=1;i<=n-1;i++) rho*= (double)(4*i-2)/(double)(i+1); /* Cat(n-1) */
  double catn=rho; rho/=pow(4.0,n);
  const char*nm[3]={"q=1","q=5","q=-1"};
  printf("n=%d words=%ld Cat=%.0f  scaled totals sqrt(pi n)*sum 1/x:",n,cnt,catn);
  for(int q=0;q<3;q++) printf(" %s %.5f",nm[q],sqrt(M_PI*n)*tot[q]); printf("\n");
  printf("t-bin  ratio to flat (mass in [t,t+1) / (rho ln2))  q=1 q=5 q=-1\n");
  for(int b=14;b<200;b++){ if(bins[0][b]==0&&bins[1][b]==0&&bins[2][b]==0) continue;
    printf("%4d  %.3f %.3f %.3f\n",b-20,bins[0][b]/(rho*log(2)),bins[1][b]/(rho*log(2)),bins[2][b]/(rho*log(2))); }
  return 0; }
