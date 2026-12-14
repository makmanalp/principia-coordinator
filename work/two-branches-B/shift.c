/* shift.c  (Dingus64, part m-d287d8d1d446)  stdlib C, exact integers (unsigned __int128).
   World d: T(n) = n/2 (n even), (3n+d)/2 (n odd).  Positive integers; d=-1 is Collatz on negatives.
   Progression p(q)=p0+S*q (odd), partner p'(q)=4p(q)+d.  Both step to z(q)=(3p+d)/2.
   Label E(q) = e  if the orbit of z(q) first arrives at m with all earlier values > m and the last odd
   state x before arrival has 3x+d = 2^e m (x may be p(q) resp. p'(q) itself: then e differs for the
   two starts, handled below);  0 if no such arrival.
   u(q) = [p(q)<2^j and label of p(q) is e0],  v(q) = [4p(q)+d<2^j and label of p'(q) is e0+2].
   Output: densities, C(h)=sum_q u(q)v(q+h) for |h|<=H, far-shift baseline, and the all-label
   statistics  Both(h)=#{q: both arrive},  Diff(h)=#{q: both arrive, labels differ}.
   usage: shift d m e0 p0 S j H [band 0|1] [stop minima...]                                  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128; typedef long long ll;
static ll d, m; static ll stopv[16]; static int nstop;
/* returns label for orbit starting at odd start n (value n itself counted as possible last odd); t = arrival time */
static int Dcount;
static int label(u128 n, int *tout){
  u128 x=n, lastodd=0; int t=0; Dcount=0;
  if (x<= (u128)m) { *tout=0; return 0; }
  for(;;){
    if (x&1){ lastodd=x; Dcount++; x=(3*x+(u128)(ll)d)>>1; } else x>>=1;   /* d may be negative: two's complement ok */
    t++;
    if (x<=(u128)m) break;
    for(int i=0;i<nstop;i++) if (x==(u128)stopv[i]) { *tout=t; return 0; }
    if (t>200000){ fprintf(stderr,"cap hit\n"); *tout=t; return 0; }
  }
  *tout=t;
  if (x!=(u128)m) return 0;
  u128 y=3*lastodd+(u128)(ll)d; int e=0;
  while (y>(u128)m){ if (y&1) return 0; y>>=1; e++; }
  return (y==(u128)m)? e:0;
}
int main(int argc,char**argv){
  if(argc<8){fprintf(stderr,"usage\n");return 1;}
  d=atoll(argv[1]); m=atoll(argv[2]); int e0=atoi(argv[3]); ll p0=atoll(argv[4]), S=atoll(argv[5]);
  int j=atoi(argv[6]); int H=atoi(argv[7]); int band= argc>8? atoi(argv[8]):0;
  nstop=0; for(int i=9;i<argc&&nstop<16;i++) stopv[nstop++]=atoll(argv[i]);
  u128 N=((u128)1)<<j;
  ll Qu=0,Qv=0;
  if ((u128)p0<N) Qu=(ll)((N-1-(u128)p0)/(u128)S)+1;
  { u128 lim=(N-1-(u128)(ll)d)/4; if ((u128)p0<=lim) Qv=(ll)((lim-(u128)p0)/(u128)S)+1; }
  unsigned char *Eu=malloc(Qu), *Ev=malloc(Qu); unsigned short *Tu=malloc(2*Qu),*Tv=malloc(2*Qu),*Du=malloc(2*Qu),*Dv=malloc(2*Qu);   /* label of p(q), label of 4p(q)+d (computed for all q<Qu) */
  double st=0, st2=0; ll narr=0; ll nu=0,nv=0;
  double lo=4.8*j, hi=4.84*j;
  for(ll q=0;q<Qu;q++){
    u128 p=(u128)p0+(u128)S*(u128)q; int t1,t2;
    int a=label(p,&t1); Du[q]=Dcount; int b=label(4*p+(u128)(ll)d,&t2); Dv[q]=Dcount; Tu[q]=t1; Tv[q]=t2;
    if (a){ st+=t1; st2+=(double)t1*t1; narr++; }
    if (band){ if(!(t1>lo&&t1<=hi)) a=0; if(!(t2>lo&&t2<=hi)) b=0; }
    Eu[q]=a; Ev[q]=b;
    if (a==e0) nu++; if (q<Qv && b==e0+2) nv++;
  }
  double mean=narr? st/narr:0, sd= narr? st2/narr-mean*mean:0;
  printf("# world d=%lld m=%lld e0=%d p0=%lld S=%lld j=%d band=%d\n",d,m,e0,p0,S,j,band);
  printf("# Qu=%lld Qv=%lld  U=%lld V=%lld  U/2^j=%.6g V/2^j=%.6g  alpha=U/Qu=%.6g beta=V/Qv=%.6g\n",Qu,Qv,nu,nv,(double)nu/(double)N,(double)nv/(double)N,(double)nu/Qu,(double)nv/Qv);
  printf("# arrivals at m (any branch) among p(q): %lld = %.5f of Qu; arrival time mean %.2f = %.4f j, sd %.2f\n",narr,(double)narr/Qu,mean,mean/j,sd>0?__builtin_sqrt(sd):0);
  /* far-shift baseline: q' in [0,Qv), q=q'+g, g in [Qv,2Qv) sampled at 2000 values */
  double base=0, bboth=0, bdiff=0; int nb=2000; if ((double)nb*Qv>4e9) nb=(int)(4e9/Qv); if(nb<20) nb=20; 
  for(int k=0;k<nb;k++){ ll g=Qv+ (ll)((double)k/nb*Qv); ll c=0,bo=0,di=0;
    for(ll qp=0;qp<Qv;qp++){ int a=Eu[qp+g], b=Ev[qp]; if(a&&b){bo++; if(a!=b)di++;} if(a==e0&&b==e0+2)c++; }
    base+=c; bboth+=bo; bdiff+=di; }
  base/=nb; bboth/=nb; bdiff/=nb;
  printf("# far-shift baseline: C=%.2f  Both=%.1f  Diff=%.1f  Diff/Both=%.4f  C/Both=%.5f\n",base,bboth,bdiff,bdiff/bboth,base/bboth);
  printf("# h  C(h)  C/base  Both  Diff  Diff/Both\n");
  ll cum=0; ll cumb=0,cumd=0;
  ll *Rh=calloc(2*H+1,sizeof(ll)); ll *Ch=calloc(2*H+1,sizeof(ll)),*Bh=calloc(2*H+1,sizeof(ll)),*Dh=calloc(2*H+1,sizeof(ll));
  for(int h=-H;h<=H;h++){ ll c=0,bo=0,di=0;
    for(ll q=0;q<Qu;q++){ ll qp=q+h; if(qp<0||qp>=Qv) continue; int a=Eu[q], b=Ev[qp]; if(a&&b){bo++; if(a!=b)di++;} if(a==e0&&b==e0+2){c++; if(Tv[qp]==Tu[q]+2 && Dv[qp]==Du[q]) Rh[h+H]++;} }
    Ch[h+H]=c; Bh[h+H]=bo; Dh[h+H]=di; }
  for(int h=-H;h<=H;h++) if (abs(h)<=10) printf("%4d %8lld %8.4f %9lld %9lld %.5f\n",h,Ch[h+H],Ch[h+H]/base,Bh[h+H],Dh[h+H],Bh[h+H]?(double)Dh[h+H]/Bh[h+H]:0);
  printf("# L  A(L)=sum_{|h|<=L}C/((2L+1)2^j)   ratio to baseline   Diff/Both(avg over 0<|h|<=L)\n");
  for(int L=1;L<=H;L*=2){ ll c=0,bo=0,di=0; for(int h=-L;h<=L;h++){ c+=Ch[h+H]; if(h){bo+=Bh[h+H]; di+=Dh[h+H];} }
    {ll rr=0; for(int h=-L;h<=L;h++) rr+=Rh[h+H]; printf("rigid(t'=t+2,D'=D)=%lld of %lld  ",rr,c);}
    printf("L=%4d  A=%.4e  ratio=%.4f  Diff/Both=%.5f\n",L,(double)c/((2.0*L+1)*(double)N),(double)c/((2.0*L+1)*base),(double)di/bo); }
  /* residue classes of h mod 5 (useful for world 5) */
  printf("# by h mod 5 over 0<|h|<=H: class  sumC/(count*base)  Diff/Both\n");
  for(int r=0;r<5;r++){ ll c=0,bo=0,di=0; int cnt=0; for(int h=-H;h<=H;h++){ if(!h) continue; if(((h%5)+5)%5!=r) continue; c+=Ch[h+H]; bo+=Bh[h+H]; di+=Dh[h+H]; cnt++; }
    printf("r=%d  ratio=%.4f  Diff/Both=%.5f\n",r,(double)c/(cnt*base),(double)di/bo); }
  return 0;
}
