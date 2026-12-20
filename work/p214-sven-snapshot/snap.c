/* Pandoro214: snapshot statistic G_k of n-d567952f7e vs the repeat test E_k of n-166c8c7cee.
   Written from the statements (extends work/p209-bk-ek/split.c, h = inf, delta = 0).
   cc -O3 -o snap snap.c -lm ; ./snap k b gate [Hfix]
   World T_b(n) = n/2 (even), (3n+b)/2 (odd); rows t in [2^k,2^(k+1)), x=3t+c (c=2 if b=1 else 1), y=3x+2b.
   gate g>0 (b=1 only): planted map; value g goes to 3^6, powers 3^j (j>=6) go to 3^(j+1) (always odd, never low).
   Strict: 1+O_i(y)-O_i(x)>0, i=1..k. J=2N, N=max{m: 4^m<=2^k 3^m}. H=floor(k^(21/40)) exactly (or Hfix).
   E: a = first i<=J with T^i y = 1; T^a x not in target cycle; no j in 1..a with T^(a-j)x = T^a x.
   G: T^J y in target cycle or (b != 5 and T^J y <= 2) [literal "<=2" for b=+-1]; and T^J x > Heff (Heff=max(H,4) if b=5).
   Prints counts and the classification of the symmetric difference. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef __int128 I;
static int B, GATE;
static const I LIM=((I)1)<<120;
static inline I st(I n){ return (n&1)?(3*n+B)/2:n/2; }
static I tgt[8]; static int ntgt=0;
static int intgt(I n){ for(int i=0;i<ntgt;i++) if(tgt[i]==n) return 1; return 0; }
/* fate in the ORIGINAL map: 0 target, 1 nontarget cycle, -1 undecided; *mu = steps to enter cycle, *mx = max on cycle */
static int fate(I n,long budget,long *mu,I *mx){
  I pw=1,lam=1,tort=n,hare=st(n); long s=1;
  while(tort!=hare){ if(pw==lam){tort=hare;pw*=2;lam=0;} hare=st(hare); lam++; s++; if(hare>LIM||s>budget) return -1; }
  I a=n,b=n; for(I i=0;i<lam;i++) b=st(b);
  long m=0; while(a!=b){a=st(a);b=st(b);m++;}
  I M=a,c=st(a); while(c!=a){ if(c>M)M=c; c=st(c);} *mu=m; *mx=M;
  return intgt(a)?0:1;
}
typedef struct { I v; int pl; } Arm;
static inline void step(Arm *A){ if(A->pl) return; if(GATE && A->v==GATE){A->pl=1;return;} A->v=st(A->v); }
static inline int odd(const Arm *A){ return A->pl ? 1 : (int)(A->v&1); }
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage: snap k b gate [Hfix]\n");return 2;}
  int k=atoi(argv[1]); B=atoi(argv[2]); GATE=atoi(argv[3]); int Hfix=argc>4?atoi(argv[4]):0;
  { I n=1; do{ tgt[ntgt++]=n; n=st(n);}while(n!=1&&ntgt<8); }
  int N=0; { for(int m=1;;m++){ /* 4^m <= 2^k 3^m  <=>  2^(2m-k) <= 3^m (no overflow for k<=40) */
    I p3=1; for(int i=0;i<m;i++) p3*=3; int e=2*m-k; if(e<=0 || (((I)1)<<e)<=p3) N=m; else break; } } int J=2*N;
  int H=1; { for(;;){ I p=1,q=1; for(int i=0;i<40;i++) p*=(I)(H+1); for(int i=0;i<21;i++) q*=(I)k; if(p<=q) H++; else break; } }
  if(Hfix>0) H=Hfix;
  int Heff=(B==5&&H<4)?4:H;
  int c=(B==1)?2:1;
  Arm *px=malloc(sizeof(Arm)*(J+3)), *py=malloc(sizeof(Arm)*(J+3));
  long long strict=0,E=0,G=0,GE=0,mod3=0, yhit=0,xhigh_a=0,xpl_a=0,Gpl=0;
  long long g_late_y=0,g_rep=0,g_tgt=0,g_oth=0;            /* G\E */
  long long e_ylow=0,e_lateT=0,e_cycon=0,e_cycpre=0,e_trT=0,e_und=0; /* E\G: why x_J low (or y not low) */
  long long G_cyc=0,G_cycpre=0,G_late=0,G_und=0;   /* fate of x_J on G rows (original map, unplanted) */
  long long P_pos=0,P_posG=0;  /* planted positive term: x hits gate at u>=k, y hits Y at v>u, v+d<=J+1 */
  I Ytar = (GATE==7)?53:(GATE==5)?85:0; int Yd=(GATE==7)?9:(GATE==5)?8:0; /* 85 -> 128 -> ... -> 1 avoids 5; 21 is 0 mod 3, never hit */
  I M=((I)1)<<k;
  for(I t=M;t<2*M;t++){
    Arm x={3*t+c,0}, y={3*(3*t+c)+2*B,0}; int gap=1,ok=1;
    for(int i=0;i<k;i++){ px[i]=x; py[i]=y; gap+=odd(&y)-odd(&x); if(gap<=0){ok=0;break;} step(&x); step(&y); }
    if(!ok) continue;
    strict++;
    for(int i=k;i<=J+1;i++){ px[i]=x; py[i]=y; step(&x); step(&y); }
    int a=-1; for(int i=0;i<=J;i++) if(!py[i].pl && py[i].v==1){a=i;break;}
    for(int i=0;i<=J+1;i++){ if(!px[i].pl && px[i].v%3==0) {mod3++;break;} if(!py[i].pl && py[i].v%3==0){mod3++;break;} }
    if(px[J].v>LIM||py[J+1].v>LIM){fprintf(stderr,"overflow\n");return 3;}
    int inE=0, rep=0;
    if(a>=0){
      yhit++; Arm xa=px[a];
      if(xa.pl||xa.v>(I)Heff) xhigh_a++; if(xa.pl) xpl_a++;
      if(xa.pl || !intgt(xa.v)){
        if(!xa.pl) for(int j=1;j<=a;j++) if(!px[a-j].pl && px[a-j].v==xa.v){rep=1;break;}
        if(!rep) inE=1;
      }
    }
    Arm yJ=py[J], xJ=px[J];
    int ylow = !yJ.pl && (intgt(yJ.v) || (B!=5 && yJ.v<=2));
    int xhigh = xJ.pl || xJ.v>(I)Heff;
    int inG = ylow && xhigh;
    if(GATE){ /* positive term of the planted control */
      int u=-1,v=-1; for(int i=k;i<=J;i++){ if(u<0 && px[i].v==GATE && !px[i].pl) u=i; }
      /* y on the original map hits Ytar: rerun y in original map */
      I yy=py[k].v; for(int i=k;i<=J+1;i++){ if(yy==Ytar){v=i;break;} yy=st(yy); }
      int ok0=1; for(int i=0;i<k;i++) if(px[i].pl||py[i].pl) ok0=0;
      if(ok0 && u>=0 && v>u && v+Yd<=J+1){ P_pos++; if(inG) P_posG++; }
    }
    E+=inE; G+=inG; if(inG&&inE) GE++;
    if(inG){ if(xJ.pl) Gpl++; else { long mu; I mx; int f=fate(xJ.v,1000000L,&mu,&mx);
        if(f<0) G_und++; else if(f==0) G_late++; else if(mu==0) G_cyc++; else G_cycpre++; } }
    if(inG && !inE){ if(a<0) g_late_y++; else if(rep) g_rep++; else if(!px[a].pl && intgt(px[a].v)) g_tgt++; else g_oth++; }
    if(inE && !inG){
      if(!ylow) e_ylow++;
      else { long mu; I mx; int f=fate(xJ.v,1000000L,&mu,&mx);
        /* x_J low: did x reach target by J? */
        if(f<0) e_und++; else if(f==0){ if(intgt(xJ.v)) e_lateT++; else e_trT++; } else { if(mu==0) e_cycon++; else e_cycpre++; } }
    }
  }
  double sk=sqrt((double)k)/ldexp(1.0,k);
  long long Gnot=G-GE, Enot=E-GE;
  printf("k=%d b=%+d gate=%d J=%d H=%d Heff=%d strict=%lld E=%lld G=%lld GandE=%lld GnotE=%lld EnotG=%lld sE=%.5f sG=%.5f sSym=%.5f "
         "mod3=%lld yhit=%lld xhigh_a=%lld xpl_a=%lld Gpl=%lld | GnotE: lateY=%lld rep=%lld tgt=%lld oth=%lld | EnotG: ynotlow=%lld xInTgtByJ=%lld xTransitToTgt=%lld xOnCyc=%lld xPreCyc=%lld und=%lld"
         " | Gfate: late=%lld onCyc=%lld preCyc=%lld und=%lld sG_noncyc=%.5f | Ppos=%lld PposInG=%lld sPpos=%.5f\n",
    k,B,GATE,J,H,Heff,strict,E,G,GE,Gnot,Enot,sk*E,sk*G,sk*(Gnot+Enot),mod3,yhit,xhigh_a,xpl_a,Gpl,
    g_late_y,g_rep,g_tgt,g_oth,e_ylow,e_lateT,e_trT,e_cycon,e_cycpre,e_und,G_late,G_cyc,G_cycpre,G_und,sk*(G-G_cyc),P_pos,P_posG,sk*P_pos);
  return 0;
}
