// Goober13: forward gated meet search for row-314 own height 1, engine-exact (ExactGateMeetWord314 semantics).
// caller B = 82+576*(r + 2^k z); forms (i,c,e) = 2^i 3^c z + e. Moves: F (forward), U, N (gates at priced sites).
// usage: gm K maxgates all314 outfile [startbit-prefix k0 r0]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
typedef struct { int c; int g; u128 e; } F;
#define MAXI 100
#define CAP 600
static F S[2][MAXI][CAP]; static int n[2][MAXI];
static u128 capA, capE; static int MAXG, ALL314; static u128 p3[80];
static long ovf=0; static int DB[8]; static void explore(int,int,int,u128,int,int);
static int siteOK(int,int,u128);
static void back(int side,int i,int c,u128 e,int g,int d){
  if(d<=0||i>=38) return;
  { u128 e2=2*e; int i2=i+1;
    if(c>=2){ if(e2%9==1 && siteOK(i2,c,e2)) explore(side,i2,c+2,9*e2-1,g+1,1);
      if(e2%81==8 && siteOK(i2,c-2,(e2+1)/9)) explore(side,i2,c-2,(e2+1)/9,g+1,2);} 
    back(side,i2,c,e2,g,d-1); }
  if(c>=1 && e%3==2){ u128 e2=(2*e-1)/3; int i2=i+1,c2=c-1;
    if(c2>=2){ if(e2%9==1 && siteOK(i2,c2,e2)) explore(side,i2,c2+2,9*e2-1,g+1,1);
      if(e2%81==8 && siteOK(i2,c2-2,(e2+1)/9)) explore(side,i2,c2-2,(e2+1)/9,g+1,2);} 
    back(side,i2,c2,e2,g,d-1); }
}
static u64 siteK(int i,int c,u128 e){
  if(i<6||c<2) return 0;
  u64 r=(u64)(e%576);
  return r==244;
  u64 h=r/288;
  if(ALL314==1) return 1;
  if(h%2==0) return 1;
  if(ALL314==2 && h%8==7) return 1;
  return 0;
}
static int siteOK(int i,int c,u128 e){
  u64 K=siteK(i,c,e); if(!K) return 0;
  if(c>=70) return 0;
  // K*2^i*3^c <= capA ; K*e < capE
  u128 sl=((u128)K*p3[c]); if(i>=40) return 0; sl<<=i; // i<40, c small enough
  return sl<=capA && (u128)K*e<capE;
}
static void explore(int side,int i,int c,u128 e,int g,int last){
  for(;;){
    { int dup=0; for(int a=0;a<n[side][i];a++) if(S[side][i][a].e==e && S[side][i][a].c==c){ if(S[side][i][a].g<=g) dup=1; else S[side][i][a].g=g; break; }
      if(dup==1) return;
      if(n[side][i]<CAP){ F*f=&S[side][i][n[side][i]++]; f->c=c; f->g=g; f->e=e; } else ovf++; }
    if(g<MAXG && c>=2){
      if(last!=2 && e%9==1 && siteOK(i,c,e)) explore(side,i,c+2,9*e-1,g+1,1);
      if(last!=1 && e%81==8 && siteOK(i,c-2,(e+1)/9)) explore(side,i,c-2,(e+1)/9,g+1,2);
    }
    if(g<MAXG) back(side,i,c,e,g,DB[g]);
    last=0;
    if(i<1) return;
    if(e&1){ e=(3*e+1)>>1; c++; } else e>>=1;
    i--;
  }
}
static int J; static u64 RHO;
static int test(int k,u64 r,int*gates){
  u128 B=244+(u128)576*RHO+(u128)576*p3[J]*r; int i0=6+k;
  capA=p3[2+J]<<i0; capE=B;
  memset(n,0,sizeof n);
  explore(0,i0,2+J,B,0,0); explore(1,i0,4+J,9*B-1,0,0);
  int best=-1;
  for(int i=0;i<MAXI;i++) for(int a=0;a<n[0][i];a++) for(int b=0;b<n[1][i];b++)
    if(S[0][i][a].c==S[1][i][b].c && S[0][i][a].e==S[1][i][b].e){ int g=S[0][i][a].g+S[1][i][b].g; if(best<0||g<best) best=g; }
  *gates=best; return best>=0;
}
static int K; static double share[64][16]; static long cnt[64][16]; static FILE*out; static long nodes=0; static time_t t0; static int TCAP;
static void rec(int k,u64 r){
  int g; nodes++;
  if((nodes&0xfffff)==0 && time(0)-t0>TCAP) { fprintf(stderr,"TIMECAP\n"); K=-1; }
  if(test(k,r,&g)){ if(g>15)g=15; share[k][g]+=1.0/(double)((u64)1<<k); cnt[k][g]++; if(g>0||k<=18) fprintf(out,"C %d %llu %d %d %llu\n",k,r,g,J,RHO); return; }
  if(k<K){ rec(k+1,r); rec(k+1,r+((u64)1<<k)); }
}
int main(int argc,char**argv){
  K=atoi(argv[1]); MAXG=atoi(argv[2]); J=atoi(argv[3]); out=fopen(argv[4],"w"); TCAP=argc>5?atoi(argv[5]):600; for(int j=0;j<8;j++) DB[j]=argc>6+j?atoi(argv[6+j]):0;
  int Kk=K; p3[0]=1; for(int j=1;j<80;j++) p3[j]=p3[j-1]*3; t0=time(0);
  u64 NR=1; for(int j=0;j<J;j++) NR*=3; for(RHO=0;RHO<NR && K>=0;RHO++) rec(0,0);
  for(int k=0;k<=Kk;k++) for(int g=0;g<16;g++) share[k][g]/=(double)NR;
  double tot=0;
  for(int k=0;k<=Kk;k++){ double s=0; long c=0; for(int g=0;g<16;g++){s+=share[k][g];c+=cnt[k][g];} tot+=s;
    printf("k=%2d cells=%8ld share=%.6f cum=%.6f | g0=%.6f g1=%.6f g2=%.6f g3+=%.6f\n",k,c,s,tot,share[k][0],share[k][1],share[k][2],s-share[k][0]-share[k][1]-share[k][2]); }
  printf("nodes=%ld ovf=%ld secs=%ld complete=%d\n",nodes,ovf,(long)(time(0)-t0),K>=0);
  return 0;
}
