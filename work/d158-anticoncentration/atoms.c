/* Dingus158: exact point masses of first-hit dates ("terminal / calendar index" in the real system).
   Written from the statements in n-d567952f7e / n-35a7408435 (not from anyone's code).
   cc -O3 -o atoms atoms.c -lm ; ./atoms k b
   World T_b(n) = n/2 (n even), (3n+b)/2 (n odd).  Rows t in [2^k, 2^(k+1)); arms x = 3t+c (c=2 if b=1 else 1), y = 3x+2b.
   Strict row: 1 + O_i(y) - O_i(x) > 0 for i = 1..k (O_i = odd inputs among the first i).
   tau_w(arm) = first date i >= 0 with T^i(arm) = w; recorded for w <= 16 up to the first visit to a cycle minimum.
   Output (all exact counts; sc = sqrt(k)):
     A  : sc * max_s P(tau_w = s) over all rows, and over strict rows, per arm and per w with mass >= 1%.
     U  : same for w = trivial-cycle minimum, conditioned on each of 32 aligned cells of t (top 5 bits): max over cells.
     R3/R5 : conditioned on t mod 3 / t mod 5 (sheets).
     E  : first passage of x below 64 at value v in [32,64): domination ratio max_{v,s} P(s,v) / (max_s P(s) * max_v P(v)), and sc*max P(s|v).
     D  : strict rows, difference tau_a(x) - tau_b(y): max_c P(diff = c | strict, both finite), for target pairs (a,b). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef unsigned __int128 U;
#define MAXT 1600
#define W 16
#define NC 8
static int B;
static inline U st(U n){ return (n&1)?(3*n+(U)(__int128)B)/2:n/2; }
static long long hA[2][2][W+1][MAXT+1];          /* [strict][arm][w][date] */
static long long *hUp; static int CB=5, NCELL=32;   /* [strict][cell][arm][date], w = 1; NCELL = 2^CB aligned cells of t */
#define hU(s2,ce,arm,d) hUp[(((size_t)(s2)*NCELL+(ce))*2+(arm))*(MAXT+1)+(d)]
static int cmpd(const void*a,const void*b){double x=*(const double*)a,y=*(const double*)b;return (x>y)-(x<y);}
static long long hR3[2][3][2][MAXT+1], hR5[2][5][2][MAXT+1];  /* fate-min hit date by sheet: any cycle min */
static long long hE[2][32][MAXT+1];              /* [strict][v-32][date], arm x, first passage below 64 */
static long long hD[NC][NC][2*MAXT+1];           /* strict rows: fate pair (ix,iy), diff */
static long long hT[3][2*MAXT+1];                /* strict rows: transient pairs (5,16),(16,5),(5,5)+(16,16) */
static long long fate[2][2][NC+1];               /* [strict][arm][cycle index or NC=undecided] */
int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage: atoms k b\n");return 2;}
  int k=atoi(argv[1]); B=atoi(argv[2]); if(argc>3) CB=atoi(argv[3]); NCELL=1<<CB; hUp=calloc((size_t)2*NCELL*2*(MAXT+1),sizeof(long long));
  U cmin[NC]; int nc=0;
  if(B==1){cmin[nc++]=1;} else if(B==-1){cmin[nc++]=1;cmin[nc++]=5;cmin[nc++]=17;}
  else if(B==5){cmin[nc++]=1;cmin[nc++]=5;cmin[nc++]=19;cmin[nc++]=23;cmin[nc++]=187;cmin[nc++]=347;}
  else {fprintf(stderr,"world?\n");return 2;}
  int c=(B==1)?2:1; U M=((U)1)<<k; const U LIM=((U)1)<<120;
  long long strict=0, rows=0;
  static unsigned char px[MAXT+2];
  for(U t=M;t<2*M;t++){
    U x0=3*t+c, y0=3*x0+(U)(__int128)(2*B);
    /* strictness through k */
    U x=x0,y=y0; int gap=1,ok=1;
    for(int i=0;i<k;i++){ gap+=(int)(y&1)-(int)(x&1); if(gap<=0){ok=0;break;} x=st(x); y=st(y); }
    rows++; strict+=ok;
    int cell=(int)((t-M)>>(k-CB)), r3=(int)(t%3), r5=(int)(t%5);
    int ft[2]; int fd[2]; int t5[2]={-1,-1}, t16[2]={-1,-1};
    for(int arm=0;arm<2;arm++){
      U v=arm?y0:x0; int f=NC, d=-1; unsigned seen=0; int passed=0;
      for(int i=0;i<=MAXT;i++){
        if(arm==0 && !passed && v<64){ passed=1; if(v>=32){ hE[0][(int)v-32][i]++; if(ok) hE[1][(int)v-32][i]++; } }
        if(v<=W){ int w=(int)v; if(!((seen>>w)&1)){ seen|=1u<<w; hA[0][arm][w][i]++; if(ok) hA[1][arm][w][i]++;
            if(w==5) t5[arm]=i; if(w==16) t16[arm]=i; } }
        int hit=-1; for(int j=0;j<nc;j++) if(v==cmin[j]){hit=j;break;}
        if(hit>=0){ f=hit; d=i; break; }
        if(v>LIM) break;
        v=st(v);
      }
      ft[arm]=f; fd[arm]=d; fate[0][arm][f]++; if(ok) fate[1][arm][f]++;
      if(f<NC){
        if(f==0){ hU(0,cell,arm,d)++; if(ok) hU(1,cell,arm,d)++; }
        hR3[0][r3][arm][d]++; hR5[0][r5][arm][d]++; if(ok){ hR3[1][r3][arm][d]++; hR5[1][r5][arm][d]++; }
      }
    }
    if(ok){
      if(ft[0]<NC && ft[1]<NC) hD[ft[0]][ft[1]][fd[0]-fd[1]+MAXT]++;
      if(t5[0]>=0 && t16[1]>=0) hT[0][t5[0]-t16[1]+MAXT]++;
      if(t16[0]>=0 && t5[1]>=0) hT[1][t16[0]-t5[1]+MAXT]++;
      if(t5[0]>=0 && t5[1]>=0) hT[2][t5[0]-t5[1]+MAXT]++;
      if(t16[0]>=0 && t16[1]>=0) hT[2][t16[0]-t16[1]+MAXT]++;
    }
  }
  (void)px;
  double sc=sqrt((double)k), R=(double)rows, S=(double)strict;
  printf("# k=%d b=%d rows=%lld strict=%lld sqrtk*strict/rows=%.4f\n",k,B,rows,strict,sc*S/R);
  for(int s2=0;s2<2;s2++) for(int arm=0;arm<2;arm++){ printf("F %s arm=%c fates:",s2?"strict":"all",arm?'y':'x');
    for(int j=0;j<nc;j++) printf(" min%d=%.4f",(int)cmin[j],fate[s2][arm][j]/(s2?S:R)); printf(" undecided=%lld\n",fate[s2][arm][NC]); }
  for(int s2=0;s2<2;s2++){ double den=s2?S:R; double gmax=0; int gw=0,ga=0,gs=0;
    for(int arm=0;arm<2;arm++) for(int w=1;w<=W;w++){ long long tot=0,mx=0; int at=0;
      for(int s=0;s<=MAXT;s++){ long long h=hA[s2][arm][w][s]; tot+=h; if(h>mx){mx=h;at=s;} }
      if(tot<0.01*den) continue;
      printf("A %s arm=%c w=%d mass=%.4f sqrtk*maxP=%.4f at=%d count=%lld  (sqrtk*maxP/mass=%.4f)\n",s2?"strict":"all",arm?'y':'x',w,tot/den,sc*mx/den,at,mx,sc*mx/(double)tot);
      if(sc*mx/den>gmax){gmax=sc*mx/den;gw=w;ga=arm;gs=at;} }
    printf("AMAX %s sqrtk*max_{w,s,arm}P=%.4f (w=%d arm=%c s=%d)\n",s2?"strict":"all",gmax,gw,ga?'y':'x',gs); }
  for(int s2=0;s2<2;s2++) for(int arm=0;arm<2;arm++){ double worst=0,best=1e9; int wc=0; long long ptot=0,pm=0; double *av=malloc(sizeof(double)*NCELL); int na=0;
    for(int s=0;s<=MAXT;s++){ long long h=0; for(int ce=0;ce<NCELL;ce++) h+=hU(s2,ce,arm,s); ptot+=h; if(h>pm) pm=h; }
    for(int ce=0;ce<NCELL;ce++){ long long tot=0,mx=0; for(int s=0;s<=MAXT;s++){ long long h=hU(s2,ce,arm,s); tot+=h; if(h>mx) mx=h; }
      if(tot<200) continue; double a=sc*mx/(double)tot; av[na++]=a; if(a>worst){worst=a;wc=ce;} if(a<best) best=a; }
    qsort(av,na,sizeof(double),cmpd);
    printf("U %s arm=%c w=min1: sqrtk*maxP(s|hit) pooled=%.4f; over %d top-bit cells (%d with >=200 hits): min=%.4f median=%.4f max=%.4f (cell %d)\n",s2?"strict":"all",arm?'y':'x',ptot?sc*pm/(double)ptot:0.0,NCELL,na,best,na?av[na/2]:0.0,worst,wc); free(av); }
  for(int s2=0;s2<2;s2++) for(int arm=0;arm<2;arm++){
    printf("R3 %s arm=%c:",s2?"strict":"all",arm?'y':'x');
    for(int r=0;r<3;r++){ long long tot=0,mx=0; for(int s=0;s<=MAXT;s++){ long long h=hR3[s2][r][arm][s]; tot+=h; if(h>mx) mx=h; } printf(" r=%d:%.4f",r,tot?sc*mx/(double)tot:0.0); }
    printf("\nR5 %s arm=%c:",s2?"strict":"all",arm?'y':'x');
    for(int r=0;r<5;r++){ long long tot=0,mx=0; for(int s=0;s<=MAXT;s++){ long long h=hR5[s2][r][arm][s]; tot+=h; if(h>mx) mx=h; } printf(" r=%d:%.4f",r,tot?sc*mx/(double)tot:0.0); }
    printf("\n"); }
  for(int s2=0;s2<2;s2++){ long long tot=0, ms=0, mv=0, mj=0; static long long ps[MAXT+1]; long long pv[32]; memset(ps,0,sizeof ps); memset(pv,0,sizeof pv);
    double condmax=0; int cv=0;
    for(int v=0;v<32;v++) for(int s=0;s<=MAXT;s++){ long long h=hE[s2][v][s]; tot+=h; ps[s]+=h; pv[v]+=h; if(h>mj) mj=h; }
    for(int s=0;s<=MAXT;s++) if(ps[s]>ms) ms=ps[s];
    int nv=0; for(int v=0;v<32;v++){ if(pv[v]>mv) mv=pv[v]; if(pv[v]>0) nv++; }
    for(int v=0;v<32;v++){ if(pv[v]*200<tot) continue; long long mx=0; for(int s=0;s<=MAXT;s++) if(hE[s2][v][s]>mx) mx=hE[s2][v][s]; double a=sc*mx/(double)pv[v]; if(a>condmax){condmax=a;cv=v+32;} }
    if(tot) printf("E %s arm=x entries=%.4f values_used=%d  sqrtk*max_s P(s)=%.4f  32*max_v P(v)=%.3f  domination max P(s,v)/(maxP(s) maxP(v))=%.3f  sqrtk*max_{v,s}P(s|v)=%.4f (v=%d)\n",
      s2?"strict":"all",tot/(s2?S:R),nv,sc*ms/(double)tot,32.0*mv/(double)tot,(double)mj*(double)tot/((double)ms*(double)mv),condmax,cv); }
  for(int a=0;a<nc;a++) for(int b2=0;b2<nc;b2++){ long long tot=0,mx=0; int at=0; for(int d=0;d<=2*MAXT;d++){ long long h=hD[a][b2][d]; tot+=h; if(h>mx){mx=h;at=d-MAXT;} }
    if(tot*1000<strict) continue;
    printf("D strict fates x->min%d y->min%d share=%.4f  max_c P(tau_x-tau_y=c | pair)=%.5f at c=%d  sqrtk*that=%.4f\n",(int)cmin[a],(int)cmin[b2],tot/S,mx/(double)tot,at,sc*mx/(double)tot); }
  const char*nm[3]={"x hits 5, y hits 16 (disjoint)","x hits 16, y hits 5 (disjoint)","same transient target (5,5) or (16,16)"};
  for(int j=0;j<3;j++){ long long tot=0,mx=0; int at=0; for(int d=0;d<=2*MAXT;d++){ long long h=hT[j][d]; tot+=h; if(h>mx){mx=h;at=d-MAXT;} }
    if(tot==0) continue;
    printf("T strict %s share=%.4f  max_c P(diff=c | pair)=%.5f at c=%d  sqrtk*that=%.4f\n",nm[j],tot/S,mx/(double)tot,at,sc*mx/(double)tot); }
  return 0;
}
