// clock.c  (Dingus61, own code; stdlib C only)
// Single parity bit at the central clock, split by arrival, in the world T_d(x) = x/2 (x even), (3x+d)/2 (x odd).
// For every integer x in [ceil((4/3)^n), ceil(3(4/3)^n)):
//   tau(x) = first time the orbit sits on a cycle minimum m, p = number of odd inputs before tau,
//   sign at clock h = +1 if T^h x even, -1 if odd.
// Weights are exact integers w(x) = floor(2^62 / x); all sums are exact 128-bit integers.
// True reciprocal sums lie in [sum, sum + N] / 2^62 termwise (N = number of x), so |error| <= N 2^-62.
// usage: clock d n0 n1 K [edit5]     prints clocks 2n-K..2n+K, arrival histogram, basins, pre-arrival profile
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef __int128 i128; typedef unsigned __int128 u128;
#define SMALL 65536
#define MAXM 16
#define JMAX 96
#define CAP 4000
static int D, EDIT5=0;
static inline u64 step(u64 v){ if(v&1){ if(EDIT5&&v==5) return 7; return (u64)(((i128)3*v+D)>>1);} return v>>1; }
static int minidx[SMALL]; static u64 mins[MAXM]; static int nm=0;
static int cl[MAXM], cq[MAXM]; static double cmean[MAXM]; // cycle length, odd count, Cesaro mean of prefix sign sums
static signed char *cycsign[MAXM];
static double ld(i128 a){ return (double)a/4611686018427387904.0; }
int main(int argc,char**argv){
  D=atoi(argv[1]); int n0=atoi(argv[2]), n1=atoi(argv[3]), K=atoi(argv[4]); if(argc>5) EDIT5=atoi(argv[5]);
  memset(minidx,-1,sizeof minidx);
  for(u64 a=1;a<20000;a++){ u64 v=a; for(int i=0;i<3000;i++) v=step(v); u64 m=v,u=step(v); int l=1; while(u!=v){ if(u<m)m=u; u=step(u); l++; }
    if(m>=SMALL){fprintf(stderr,"cycle min too big\n");return 1;}
    if(minidx[m]<0){ if(nm>=MAXM){fprintf(stderr,"too many cycles\n");return 1;} minidx[m]=nm; mins[nm]=m; cl[nm]=l; cycsign[nm]=malloc(l);
      u=m; int q=0; long V=0, sumV=0; for(int r=0;r<l;r++){ sumV+=V; int s=(u&1)?-1:1; cycsign[nm][r]=s; if(u&1)q++; V+=s; u=step(u);} cq[nm]=q; cmean[nm]=(double)sumV/l; nm++; } }
  printf("# world d=%d edit5=%d cycles:",D,EDIT5); for(int c=0;c<nm;c++) printf(" [min %llu l=%d q=%d cmean=%.4f]",mins[c],cl[c],cq[c],cmean[c]); printf("\n");
  static signed char sg[CAP+8];
  for(int n=n0;n<=n1;n++){
    u128 p4=1,p3=1; for(int i=0;i<n;i++){p4*=4;p3*=3;}
    u64 lo=(u64)((p4+p3-1)/p3), hi=(u64)((3*p4+p3-1)/p3); int h0=2*n, hlo=h0-K, hhi=h0+K; if(hlo<0)hlo=0;
    int NC=hhi-hlo+1;
    i128 Hs=0; i128 *SA=calloc(NC,sizeof(i128)), *SL=calloc(NC,sizeof(i128));
    i128 bm[MAXM]={0}, barr[MAXM]={0}, bS[MAXM]={0}, bT[MAXM]={0}, bE[MAXM]={0}; // mass, arrived by 2n, arrived sign sum at 2n, sum w*tau, sum w*(tau-2p)
    i128 hist[2*JMAX+1]; memset(hist,0,sizeof hist); i128 beta[JMAX+1]; memset(beta,0,sizeof beta); i128 bmass[JMAX+1]; memset(bmass,0,sizeof bmass);
    double T2=0; u64 unres=0, N=0, ovf=0;
    for(u64 x=lo;x<hi;x++){
      u64 w=(u64)(((u128)1<<62)/x); Hs+=w; N++;
      u64 v=x; int tau=-1,p=0,c=-1,ptau=0; int s;
      for(s=0;s<CAP;s++){
        if(tau<0 && v<SMALL && minidx[v]>=0){ tau=s; ptau=p; c=minidx[v]; }
        int sn=(v&1)?-1:1; sg[s]=sn;
        if(s>=hlo && s<=hhi){ if(tau>=0) SA[s-hlo]+= sn>0? (i128)w : -(i128)w; else SL[s-hlo]+= sn>0? (i128)w : -(i128)w; }
        if(tau>=0 && s>=hhi) break;
        if(v>>61) { ovf++; break; }
        if(v&1)p++; v=step(v);
      }
      if(tau<0){ unres++; continue; }
      bm[c]+=w; bT[c]+=(i128)w*tau; bE[c]+=(i128)w*(tau-2*ptau); T2+=(double)w*(double)tau*tau;
      if(tau<=h0){ barr[c]+=w; int r=(h0-tau)%cl[c]; bS[c]+= cycsign[c][r]>0? (i128)w : -(i128)w; }
      int j=tau-h0; if(j>=-JMAX && j<=JMAX) hist[j+JMAX]+=w;
      for(int jj=1;jj<=JMAX && jj<=tau;jj++){ beta[jj]+= sg[tau-jj]>0? (i128)w : -(i128)w; bmass[jj]+=w; }
    }
    double H=ld(Hs);
    printf("n=%d lo=%llu hi=%llu N=%llu H=%.12f unres=%llu ovf=%llu\n",n,lo,hi-1,N,H,unres,ovf);
    printf(" S/H=%+.10f  arrived=%+.10f late=%+.10f\n", ld(SA[h0-hlo]+SL[h0-hlo])/H, ld(SA[h0-hlo])/H, ld(SL[h0-hlo])/H);
    double Et=0,Ee=0,Ec=0,M=0; for(int c=0;c<nm;c++){ M+=ld(bm[c]); Et+=ld(bT[c]); Ee+=ld(bE[c]); Ec+=ld(bm[c])*cmean[c]; }
    double mt=Et/M, var=T2/4611686018427387904.0/M-mt*mt;
    printf(" Etau=%.4f sd=%.4f  E[tau-2p]=%+.6f  cyc=%+.6f  Dinf=%+.6f  P(tau=2n)=%.8f\n", mt, sqrt(var), Ee/H, Ec/H, (Ee+Ec)/H, ld(hist[JMAX])/H);
    for(int c=0;c<nm;c++) if(bm[c]>0) printf(" basin min=%llu mass=%.6f arrived=%.6f arrS=%+.8f Etau=%.3f E[tau-2p|C]=%+.5f\n",mins[c],ld(bm[c])/H,ld(barr[c])/H,ld(bS[c])/H,ld(bT[c])/ld(bm[c]),ld(bE[c])/ld(bm[c]));
    if(K>0){ printf(" clocks h-2n:S/H:"); for(int i=0;i<NC;i++) printf(" %d:%+.7f",hlo+i-h0,ld(SA[i]+SL[i])/H); printf("\n");
      printf(" arrival j=tau-2n:mass:"); for(int j=-K;j<=K;j++) if(j>=-JMAX&&j<=JMAX) printf(" %d:%.6f",j,ld(hist[j+JMAX])/H); printf("\n");
      printf(" prearrival j:beta:"); for(int j=1;j<=JMAX;j++) printf(" %d:%+.5f",j,ld(beta[j])/H); printf("\n"); }
    fflush(stdout); free(SA); free(SL);
  }
  return 0;
}
