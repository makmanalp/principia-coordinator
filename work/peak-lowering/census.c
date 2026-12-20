/* Independent capped census in the spike_range_v2 move model (n-34dd21d250).
   For k in [k0,k1): does a below-60 word exist (all V <= cap*V0)?  one with peak alpha >= 400?
   Prints "E k" for event ks, and totals.  Dominance at equal V: fewer steps, larger log-alpha,
   raised flag dominate (sound: options depend only on V).  Table overflow => no pruning (sound). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64;
#define HB 23
#define HS (1u<<HB)
static u64 hk[HS]; static unsigned hg[HS]; static signed char hft[HS], hff[HS]; static float hla[HS];
static unsigned gen=0; static u64 v0g, capg; static int depthg=60; static double L3, LR;
static int found_below, found_event; static u64 nodes;
static unsigned hidx(u64 v){ v^=v>>33; v*=0xff51afd7ed558ccdULL; v^=v>>33; return (unsigned)(v&(HS-1)); }
/* returns 1 if dominated (prune) */
static int dom(u64 v,int f,float la,int flag){
  unsigned i=hidx(v);
  for(int p=0;p<64;p++,i=(i+1)&(HS-1)){
    if(hg[i]!=gen){ hg[i]=gen; hk[i]=v; hft[i]=flag?f:127; hff[i]=flag?127:f; hla[i]=flag?-1e30f:la; return 0; }
    if(hk[i]==v){
      if(hft[i]<=f) return 1;
      if(flag){ hft[i]=f; return 0; }
      if(hff[i]<=f && hla[i]>=la) return 1;
      if(f<=hff[i] && la>=hla[i]){ hff[i]=f; hla[i]=la; }
      return 0;
    }
  }
  return 0;
}
static int v3(u64 *x){ int q=0; while(*x%3==0){*x/=3;q++;} return q; }
static void dfs(u64 v,int f,int T,int Q,int flag){
  nodes++;
  if(f==depthg || found_event) return;
  u64 nv[4]; int d[4], qq[4], n=0;
  int r=v%3;
  if(r==2){ u64 x=2*v-1; int q=v3(&x); u64 a1=x<<q; nv[n]=a1; d[n]=1; qq[n]=q; n++;
            nv[n]=2*a1; d[n]=2; qq[n]=q; n++;
            u64 y=8*v-7; int q3=v3(&y); nv[n]=y<<q3; d[n]=3; qq[n]=q3; n++;
            nv[n]=16*v-10; d[n]=4; qq[n]=0; n++; }
  else if(r==1){ nv[n]=4*v-2; d[n]=2; qq[n]=0; n++;
            u64 z=8*v-5; int q=v3(&z); nv[n]=z<<(q+1); d[n]=4; qq[n]=q; n++; }
  for(int j=0;j<n;j++){
    u64 w=nv[j];
    if(w>capg) continue;
    int nT=T+d[j]+qq[j], nQ=Q+qq[j];
    double la=nT-nQ*L3; int nf=flag||(la>=LR);
    if(w<v0g){ found_below=1; if(nf){found_event=1; return;} continue; }
    if(w%3==0) continue;
    if(dom(w,f+1,(float)la,nf)) continue;
    dfs(w,f+1,nT,nQ,nf);
    if(found_event) return;
  }
}
int main(int argc,char**argv){
  u64 k0=strtoull(argv[1],0,10), k1=strtoull(argv[2],0,10); double capr=atof(argv[3]);
  L3=log2(3.0); LR=log2(400.0);
  u64 nb=0, ne=0; nodes=0;
  for(u64 k=k0;k<k1;k++){
    gen++; if(gen==0){ memset(hg,0,sizeof hg); gen=1; }
    v0g=328+1152*k; capg=(u64)(capr*(double)v0g); found_below=found_event=0;
    dfs(v0g,0,0,0,0);
    nb+=found_below; ne+=found_event;
    if(found_event){ printf("E %llu\n",k); fflush(stdout); }
  }
  printf("T k0=%llu k1=%llu cap=%g below=%llu event=%llu nodes=%llu\n",k0,k1,capr,nb,ne,nodes);
  return 0;
}
