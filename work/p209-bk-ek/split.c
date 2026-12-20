/* Fast B_k/E_k split of n-166c8c7cee, with fate classification of the E rows.
   cc -O3 -o split split.c -lm ; ./split k b [z] [h] [delta] [fates]
   World T_b(n) = n/2 (even), (3n+b)/2 (odd). Rows t in [2^k,2^(k+1)), x=3t+c (c=2 if b=1 else 1), y=3x+2b.
   Strict: 1+O_i(y)-O_i(x)>0, i=1..k. J = 2N + floor(2 theta sqrt(N) z), N = max{m: 4^m <= 2^k 3^m}.
   a = tau(y) first i<=J with T^i y = 1. Test time s = a + delta (delta>=0, fixed extra x-time).
   If T^s x not in target cycle (cycle of 1): B if T^s x = T^(s-j) x for some 1<=j<=min(h,s), else E.
   E rows are classified by the eventual fate of T^s x (exact, 128-bit, overflow flagged):
     ET_le  : reaches target cycle at a time <= J (late finite hit inside the window)
     ET_gt  : reaches target cycle after J
     EC_in  : nontrivial cycle of length L<=h, T^s x already on it but < one period on it
     EC_pre : nontrivial cycle of length L<=h, T^s x not yet on it (transient)
     EC_cut : nontrivial cycle with L>h (excluded by the period cutoff)
     EU     : undecided within the budget (or overflow)
   With fates=1 also tallies the fate of x for every strict row (basin shares on rows). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
typedef __int128 I;
static int B;
static inline I st(I n){ return (n&1)?(3*n+B)/2:n/2; }
static I tgt[64]; static int ntgt=0;
static int intgt(I n){ for(int i=0;i<ntgt;i++) if(tgt[i]==n) return 1; return 0; }
#define MAXC 64
static I cmin[MAXC]; static int clen[MAXC]; static int ncyc=0;
static long long bcnt[MAXC], ecnt[MAXC], fcnt[MAXC]; static long long fund=0;
static const I LIM = ((I)1)<<120;
/* fate of n: returns cycle index (0 = target), or -1 undecided; sets *len and *mu (steps to enter cycle). */
static int fate(I n, long budget, int *len, long *mu){
  /* Brent */
  I pw=1, lam=1; I tort=n, hare=st(n); long steps=1;
  while(tort!=hare){
    if(pw==lam){ tort=hare; pw*=2; lam=0; }
    hare=st(hare); lam++; steps++;
    if(hare>LIM || steps>budget) return -1;
  }
  /* find mu */
  I a=n, b=n; for(I i=0;i<lam;i++) b=st(b);
  long m=0; while(a!=b){ a=st(a); b=st(b); m++; }
  I mn=a, c=st(a); while(c!=a){ if(c<mn) mn=c; c=st(c); }
  *len=(int)lam; *mu=m;
  for(int i=0;i<ncyc;i++) if(cmin[i]==mn) return i;
  if(ncyc>=MAXC){ fprintf(stderr,"too many cycles\n"); exit(3); }
  cmin[ncyc]=mn; clen[ncyc]=(int)lam; return ncyc++;
}
static void pr(I v, char *buf){ char t[64]; int i=0; if(v==0){strcpy(buf,"0");return;} while(v>0){t[i++]='0'+(int)(v%10); v/=10;} int j=0; while(i>0) buf[j++]=t[--i]; buf[j]=0; }
int main(int argc,char**argv){
  if(argc<3){ fprintf(stderr,"usage: split k b [z] [h] [delta] [fates]\n"); return 2; }
  int k=atoi(argv[1]); B=atoi(argv[2]);
  double z=argc>3?atof(argv[3]):0.0; long h=argc>4?atol(argv[4]):1000000000L;
  int delta=argc>5?atoi(argv[5]):0; int dofates=argc>6?atoi(argv[6]):0; int Jfix=argc>7?atoi(argv[7]):0;
  if(k<4||k>30||B%2==0||B%3==0){ fprintf(stderr,"bad args\n"); return 2; }
  /* target cycle: cycle through 1 */
  { I n=1; do{ tgt[ntgt++]=n; n=st(n);}while(n!=1 && ntgt<64); }
  { int L; long mu; fate(1,1000,&L,&mu); } /* registers target as cycle 0 */
  int N=0; { I v=4,w=((I)3)<<k; while(v<=w){ N++; v*=4; w*=3; } }
  double g=log2(3.0), th=g/(2-g);
  int J=2*N + (z==0?0:(int)floor(2*th*sqrt((double)N)*z)); if(Jfix>0) J=Jfix;
  int S=J+delta+1;
  I *path=malloc(sizeof(I)*(S+1));
  long long strict=0,F=0,R=0,Bk=0,Ek=0, ETle=0,ETgt=0,ECin=0,ECpre=0,ECcut=0,EU=0, outside=0;
  long long lagsum=0, D0=0, D01=0; /* sum over EC rows of (entry+L) - s : extra time needed for detection */
  int c=(B==1)?2:1;
  I M=((I)1)<<k;
  for(I t=M;t<2*M;t++){
    I x=3*t+c, y=3*x+2*B; int gap=1, ok=1;
    I x0=x;
    for(int i=0;i<k;i++){ gap+=(int)(y&1)-(int)(x&1); if(gap<=0){ok=0;break;} x=st(x); y=st(y); }
    if(!ok) continue;
    strict++;
    /* continue: x,y now at time k; rebuild x path from time 0 */
    x=x0; path[0]=x; for(int i=1;i<k;i++){ x=st(x); path[i]=x; }
    int hitx=0,hity=0,a=-1;
    for(int i=0;i<k;i++) if(path[i]==1) hitx=1;
    I xi = (k>0)? st(path[k-1]) : x0;
    I yi = y, yJ = 0;
    for(int i=k;i<=J;i++){
      path[i]=xi; if(xi==1) hitx=1;
      if(!hity && yi==1){ hity=1; a=i; }
      if(i==J) yJ=yi;
      xi=st(xi); yi=st(yi);
    }
    /* lag-window misses of n-a41988e335 at clock J: A={0}: T^J x != T^J y; A={0,1}: also != T^(J+1) y */
    if(path[J]!=yJ){ D0++; if(path[J]!=yi) D01++; }
    if(hitx&&!hity) F++; if(hity&&!hitx) R++;
    if(dofates){ int L; long mu; int f=fate(x0,10000000L,&L,&mu); if(f<0) fund++; else fcnt[f]++; }
    if(a<0) continue;
    int s=a+delta;
    for(int i=J+1;i<=s;i++) path[i]=st(path[i-1]);
    I xs=path[s];
    if(intgt(xs)) continue;
    outside++;
    int rep=0; long jm = h<s?h:s;
    for(long j=1;j<=jm;j++) if(path[s-j]==xs){rep=1;break;}
    if(rep){ Bk++; int L; long mu; int f=fate(xs,10000000L,&L,&mu); if(f>=0) bcnt[f]++; continue; }
    Ek++;
    int L; long mu; int f=fate(xs,10000000L,&L,&mu);
    if(f<0){ EU++; continue; }
    ecnt[f]++;
    if(f==0){ /* time of first hit of target: s+mu, entry into the cycle of 1 */
      if(s+mu<=J) ETle++; else ETgt++;
    } else if(L>h) ECcut++;
    else { if(mu==0) ECin++; else ECpre++; lagsum += mu + L; }
  }
  double sk=sqrt((double)k)/ldexp(1.0,k);
  printf("k=%d b=%+d z=%g J=%d h=%ld delta=%d strict=%lld F=%lld R=%lld outside=%lld B=%lld E=%lld "
         "ET_le=%lld ET_gt=%lld EC_in=%lld EC_pre=%lld EC_cut=%lld EU=%lld sB=%.6f sE=%.6f meanlagEC=%.2f D0=%lld D01=%lld\n",
         k,B,z,J,h,delta,strict,F,R,outside,Bk,Ek,ETle,ETgt,ECin,ECpre,ECcut,EU,sk*Bk,sk*Ek,
         (ECin+ECpre)?(double)lagsum/(ECin+ECpre):0.0, D0, D01);
  char buf[64];
  printf("  cycles(min:len:B:E%s)", dofates?":fate":"");
  for(int i=0;i<ncyc;i++){ pr(cmin[i],buf); printf(" %s:%d:%lld:%lld",buf,clen[i],bcnt[i],ecnt[i]); if(dofates) printf(":%lld",fcnt[i]); }
  if(dofates) printf(" undecided:%lld",fund);
  printf("\n");
  return 0;
}
