// Exact: failing negative integer parents. k=-1..-N, B=10+144k, U=9B-1. fate = cycle minimum (-1,-5,-17) or 0 if other/too long.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 I;
static int fate(I x){ // x<0
  for(int i=0;i<100000;i++){
    if(x==-1) return 1; if(x==-5) return 5; if(x==-17) return 17;
    if(x&1) x=(3*x+1)/2; else x/=2;
  }
  return 0;
}
int main(int argc,char**argv){
  long N=atol(argv[1]); unsigned char*f=malloc(N+1); long cnt=0,bad=0; long pair[4][4]; memset(pair,0,sizeof pair);
  int idx[18]; idx[1]=1; idx[5]=2; idx[17]=3; idx[0]=0;
  for(long j=1;j<=N;j++){ I B=10-(I)144*j; int a=fate(B), b=fate(9*B-1); if(!a||!b) bad++; f[j]=(a!=b); cnt+=f[j]; pair[idx[a]][idx[b]]++; if(j==200000) printf("fail k=-1..-200000: %ld = %.4f\n",cnt,cnt/200000.0);}
  printf("N=%ld fail=%ld (%.4f) unresolved=%ld\n",N,cnt,(double)cnt/N,bad);
  printf("pairs (B-cycle,U-cycle) rows/cols 0,-1,-5,-17:\n"); for(int a=0;a<4;a++){for(int b=0;b<4;b++)printf("%ld ",pair[a][b]);printf("\n");}
  // density: class of k mod M=2^a 3^b ; k=-j ; for each class min j failing, and min j NOT failing
  for(int a=0;a<=14;a++) for(int b=0;b<=6;b++){ long M=1L<<a; for(int i=0;i<b;i++) M*=3; if(M*8>N||M<2) continue;
    long *mf=calloc(M,sizeof(long)),*mn=calloc(M,sizeof(long)); 
    for(long j=1;j<=N;j++){ long r=j%M; if(f[j]){ if(!mf[r]) mf[r]=j; } else if(!mn[r]) mn[r]=j; }
    long wf=0,wn=0,ef=0,en=0; for(long r=0;r<M;r++){ if(!mf[r]) ef++; else { long m=(mf[r]+M-1)/M; if(m>wf) wf=m;} if(!mn[r]) en++; else { long m=(mn[r]+M-1)/M; if(m>wn) wn=m;} }
    printf("a=%d b=%d M=%ld: classes with no failing k in range: %ld; worst first failing multiple m=%ld | no non-failing: %ld; worst m=%ld\n",a,b,M,ef,wf,en,wn);
    free(mf);free(mn);}
  return 0;}
