// Merge census for the -1 lattice lines x_j = 3^{-j} w - 1 (j in [JMIN,JMAX]), w odd mod 2^K.
// T^a(x_j) = (3^{o-j} w + (c-3^o))/2^a ; lines j,j' have merged by step K iff signatures (o-j, c-3^o) agree at a=K.
// served: line 0 connected (union-find over all lines) to some line j>=PAID.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define JMIN (-12)
#define JMAX 24
#define NL (JMAX-JMIN+1)
typedef unsigned long long u64; typedef long long i64;
static int par[NL];
static int fnd(int x){while(par[x]!=x){par[x]=par[par[x]];x=par[x];}return x;}
int main(int argc,char**argv){
  int K=atoi(argv[1]); int PAID=argc>2?atoi(argv[2]):8;
  u64 mask=(K==64)?~0ULL:((1ULL<<K)-1);
  u64 inv3=0xAAAAAAAAAAAAAAABULL; // 3^{-1} mod 2^64
  i64 p3[64]; p3[0]=1; for(int i=1;i<40;i++)p3[i]=p3[i-1]*3;
  u64 served=0,servedDown=0,served3=0,tot=0; u64 hist[NL]; for(int i=0;i<NL;i++)hist[i]=0;
  u64 fork1=0;
  for(u64 w=1; w<=mask; w+=2){
    int so[NL]; i64 sc[NL];
    for(int j=JMIN;j<=JMAX;j++){
      u64 f=w; if(j>0) for(int i=0;i<j;i++) f*=inv3; else for(int i=0;i<-j;i++) f*=3;
      u64 x=(f-1)&mask; int o=0; i64 c=0;
      for(int a=0;a<K;a++){ if(x&1){ x=(3*x+1)>>1; c=3*c+((i64)1<<a); o++; } else x>>=1; x&=mask; }
      // note: after a steps only K-a low bits are exact; parity used at step a needs bit 0 of exact T^a: ok.
      so[j-JMIN]=o-j; sc[j-JMIN]=c-p3[o];
    }
    for(int i=0;i<NL;i++)par[i]=i;
    for(int i=0;i<NL;i++)for(int k=i+1;k<NL;k++) if(so[i]==so[k]&&sc[i]==sc[k]) par[fnd(i)]=fnd(k);
    int r0=fnd(0-JMIN); int s=0,s3=0,best=-99;
    for(int j=JMIN;j<=JMAX;j++) if(fnd(j-JMIN)==r0){ if(j>=PAID)s=1; if(j==3)s3=1; if(j>best)best=j; }
    // down-only variant: unions among lines j>=0 only
    for(int i=0;i<NL;i++)par[i]=i;
    for(int i=-JMIN;i<NL;i++)for(int k=i+1;k<NL;k++) if(so[i]==so[k]&&sc[i]==sc[k]) par[fnd(i)]=fnd(k);
    r0=fnd(0-JMIN); int sd=0; for(int j=PAID;j<=JMAX;j++) if(fnd(j-JMIN)==r0) sd=1;
    if(s&&getenv("PW"))printf("W %llu\n",w); tot++; served+=s; servedDown+=sd; served3+=(s||s3); hist[best-JMIN]++;
  }
  printf("K=%d paid>=%d classes=%llu served=%llu (%.6f) down-only=%llu (%.6f) served-if-line-j3-paid=%llu (%.6f)\n",K,PAID,tot,served,(double)served/tot,servedDown,(double)servedDown/tot,served3,(double)served3/tot);
  printf("  lowest line (largest j) in line-0 component: "); for(int j=0;j<=JMAX;j++) if(hist[j-JMIN]) printf("j=%d:%.5f ",j,(double)hist[j-JMIN]/tot); printf("\n");
  return 0;}
