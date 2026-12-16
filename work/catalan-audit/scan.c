// Audit scan (own code, from the written spec). For T_q(x)= x/2 | (3x+q)/2 and every odd x<=N:
// first passage tau of (#odd-#even)=2; if tau=2n (n<=NMAX, x<4^n) add 1/x to bins of n:
//  b0 [1,X_n 2^{-sqrt n}]  b1 (..,X_n 2^{-sqrt(n)/2}]  b2 (..,X_n]  b3 (X_n, X_n 2^{sqrt(n)/2}]  b4 (.., X_n 2^{sqrt n}]  b5 (.., Y_n]  b6 (Y_n, N]
// Also basin census of all starts <=NB by cycle minimum. usage: scan q log2N NMAX
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define MAXN 128
int main(int argc,char**argv){
  long q=atol(argv[1]); int lg=atoi(argv[2]); int NMAX=atoi(argv[3]);
  unsigned long long N=1ULL<<lg;
  static double bin[MAXN][7]; static long cnt[MAXN][7]; double lX[MAXN],sq[MAXN],lY[MAXN];
  for(int n=1;n<=NMAX;n++){ lX[n]=n*log2(4.0/3.0); sq[n]=sqrt((double)n); lY[n]=lX[n]+pow((double)n,2.0/3.0); }
  for(unsigned long long x0=1;x0<=N;x0+=2){
    long long x=(long long)x0; int e=0,t=0,n=0;
    while(t<2*NMAX){
      if(x&1){ x=(3*x+q)/2; e++; } else { x/=2; e--; }
      t++;
      if(e==2){ n=t/2; break; }
      if(q==1 && x==1) break;            // 1,2 cycle: excess never records again
      if(e< -2*NMAX) break;
    }
    if(!n) continue;
    if(2*n<lg && x0>=(1ULL<<(2*n))) continue;   // only least residues x<4^n
    double l=log2((double)x0)-lX[n]; int b;
    if(l<=-sq[n]) b=0; else if(l<=-sq[n]/2) b=1; else if(l<=0) b=2; else if(l<=sq[n]/2) b=3; else if(l<=sq[n]) b=4; else if(l<=lY[n]-lX[n]) b=5; else b=6;
    bin[n][b]+=1.0/(double)x0; cnt[n][b]++;
  }
  printf("# q=%ld N=2^%d ; columns scaled by sqrt(pi n); cntW = #hits in X_n*2^[-sqrt n, sqrt n]; valid flags: W if X_n 2^sqrt(n)<=N, Y if Y_n<=N\n",q,lg);
  printf("# n  M[1,Xn 2^-sq]  M(..,Xn 2^-sq/2]  M(..,Xn]  M(Xn,Xn 2^sq/2]  M(..,Xn 2^sq]  M(..,Yn]  M(Yn,N] | Mlow=M[1,Xn] Mmid=M(Xn,Yn] cntLow cntW okW okY\n");
  for(int n=1;n<=NMAX;n++){
    double c=sqrt(M_PI*n);
    printf("%3d",n); for(int b=0;b<7;b++) printf(" %.5f",c*bin[n][b]);
    printf(" | %.5f %.5f %ld %ld %d %d\n",c*(bin[n][0]+bin[n][1]+bin[n][2]),c*(bin[n][3]+bin[n][4]+bin[n][5]),
      cnt[n][0]+cnt[n][1]+cnt[n][2],cnt[n][1]+cnt[n][2]+cnt[n][3]+cnt[n][4]+(0), lX[n]+sq[n]<=lg, lY[n]<=lg);
  }
  // basin census: all starts 1..NB, classify by minimum of the limit cycle
  int lb=22; unsigned long long NB=1ULL<<lb; long mins[64]; long cn[64]; int nm=0;
  for(unsigned long long x0=1;x0<=NB;x0++){
    long long x=(long long)x0; int steps=0;
    // iterate until we are surely in a cycle: Brent-free: run until x<=4096 then walk 4096 steps taking min
    while(x>4096 && steps<100000){ x=(x&1)?(3*x+q)/2:x/2; steps++; }
    long long m=x; for(int i=0;i<2000;i++){ x=(x&1)?(3*x+q)/2:x/2; }
    m=x; for(int i=0;i<200;i++){ x=(x&1)?(3*x+q)/2:x/2; if(x<m)m=x; }
    int k; for(k=0;k<nm;k++) if(mins[k]==m) break;
    if(k==nm){ if(nm<64){mins[nm]=m;cn[nm]=0;nm++;} else continue; }
    cn[k]++;
  }
  printf("# basin census of starts 1..2^%d by cycle minimum (natural density):\n",lb);
  for(int k=0;k<nm;k++) printf("#  min=%ld  density=%.5f\n",mins[k],(double)cn[k]/(double)NB);
  return 0;
}
