// Dingus107: Syracuse 3-adic law tables Q_n(y)=P(Y = y mod 3^n), Y=sum 3^{i-1}2^{-A_i}, a_i geometric(1/2).
// Stats: delta_n, ||r_n||_L1, moments, M_n; one-step errors E_d(n) in world 3x+d; class / tree sums.
// usage: syr N d Kmax target1 target2 ...
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
typedef uint64_t u64; typedef int64_t i64;
static int N; static double *Q[24]; static u64 P3[41];
static u64 dinv[24]; static int D;
static u64 modinv(u64 a,u64 m){ // m=3^k, a unit; use a^{phi-1}
  u64 e=m/3*2-1,r=1,b=a%m; while(e){ if(e&1) r=(unsigned __int128)r*b%m; b=(unsigned __int128)b*b%m; e>>=1;} return r; }
static inline int kof(u64 n){ int k=2; while(P3[k]<n) k++; return k; }
static inline double hd(int k,u64 m){ u64 r=(unsigned __int128)(m%P3[k])*dinv[k]%P3[k]; return 2.0*(double)P3[k-1]*Q[k][r]; }
static inline double Hd(u64 m){ return hd(kof(m),m)/(double)m; }
int main(int argc,char**argv){
  N=atoi(argv[1]); D=atoi(argv[2]); int Kmax=atoi(argv[3]);
  int nt=argc-4; u64 tg[16]; for(int i=0;i<nt;i++) tg[i]=strtoull(argv[4+i],0,10);
  P3[0]=1; for(int i=1;i<=40;i++) P3[i]=P3[i-1]*3;
  Q[1]=calloc(3,sizeof(double)); Q[1][1]=1.0/3; Q[1][2]=2.0/3;
  double Hprev=-(1.0/3*log(1.0/3)+2.0/3*log(2.0/3));
  const double L3=log(3.0), G=log(4.0/3);
  printf("# n  sumQ  delta_{n-1}  ||r_{n-1}||_L1  E h^1.5  E h^2  E h^-0.5  E h^-1  min h  max h  M_n  M_n/n  M_n-M_{n-1}\n");
  double Mprev=0;
  for(int n=2;n<=N;n++){
    u64 M=P3[n], Mp=P3[n-1], L=2*Mp, inv2=(M+1)/2;
    Q[n]=calloc(M,sizeof(double)); double *q=Q[n], *qp=Q[n-1];
    #define GZ(z) (((z)%3==1)? qp[((z)-1)/3] : 0.0)
    double F=0,w=1; u64 z=1; for(int a=0;a<1100;a++){ F+=w*GZ(z); w*=0.5; z=z*2%M; }
    z=1;
    for(u64 i=0;i<L;i++){ q[z]=F-GZ(z); z=(unsigned __int128)z*inv2%M; F=GZ(z)+0.5*F; }
    double s=0,H=0,l1=0,m15=0,m2=0,mm05=0,mm1=0,mn=1e300,mx=0,Mn=0;
    for(u64 y=0;y<M;y++){ if(y%3==0) continue; double p=q[y]; s+=p; if(p>0) H-=p*log(p);
      l1+=fabs(p-qp[y%Mp]/3); double h=2.0*(double)Mp*p; m15+=pow(h,1.5); m2+=h*h; mm05+=1/sqrt(h); mm1+=1/h; if(h<mn)mn=h; if(h>mx)mx=h;
      if(y&1) Mn+=h/(double)y; }
    double nu=2.0*(double)Mp;
    printf("%2d %.12f %.6e %.6e %.5f %.5f %.5f %.5f %.4e %.4f %.8f %.8f %.8f\n",n,s,L3-(H-Hprev),l1,m15/nu,m2/nu,mm05/nu,mm1/nu,mn,mx,Mn,Mn/n,Mn-Mprev);
    fflush(stdout); Hprev=H; Mprev=Mn;
  }
  // world part
  for(int k=1;k<=N;k++){ i64 dm=((i64)D% (i64)P3[k]+(i64)P3[k])%(i64)P3[k]; dinv[k]=modinv((u64)dm,P3[k]); }
  if(Kmax>N-1) Kmax=N-1;
  u64 X=P3[Kmax];
  printf("# world d=%d  Kmax=%d  X=%llu\n",D,Kmax,(unsigned long long)X);
  // q_n(y)=h_n(y)/y for small y
  u64 ys[]={1,5,7,11,13,17,19,23,25,29,31,35,37,41,43,47};
  printf("# 3/G * h_n(y)/y by n (world d): cols n then y=1,5,7,11,13,17,19,23,25,29,31\n");
  for(int n=2;n<=N;n++){ if(n<N-5 && n%3) continue; printf("qn %2d",n); for(int i=0;i<11;i++) printf(" %.6f",3/G*hd(n,ys[i])/(double)ys[i]); printf("\n"); }
  // classes and target masks
  int32_t *cls=malloc((X+1)*sizeof(int32_t)); uint16_t *msk=calloc(X+1,sizeof(uint16_t));
  for(u64 n=1;n<=X;n++){
    i64 v=(i64)n; int steps=0; 
    if(n<=2000){ // brute force: iterate, find cycle min, record targets
      uint16_t m=0; i64 u=v; for(int j=0;j<20000;j++){ for(int t=0;t<nt;t++) if((u64)u==tg[t]) m|=1<<t; u=(u&1)?(3*u+D)/2:u/2; }
      i64 mn=u; i64 u0=u; do{ u=(u&1)?(3*u+D)/2:u/2; if(u<mn) mn=u; }while(u!=u0);
      cls[n]=(int32_t)mn; msk[n]=m; continue; }
    do{ v=(v&1)?(3*v+D)/2:v/2; steps++; }while(v>=(i64)n && steps<100000);
    if(v>=(i64)n){ fprintf(stderr,"no drop at %llu\n",(unsigned long long)n); cls[n]=-1; continue; }
    cls[n]=cls[v]; msk[n]=msk[v];
  }
  // sums
  #define MAXC 64
  int32_t cid[MAXC]; int nc=0; double Sc[MAXC]; memset(Sc,0,sizeof Sc); u64 cnt[MAXC]; memset(cnt,0,sizeof cnt);
  double St[16]; memset(St,0,sizeof St); u64 tcnt[16]; memset(tcnt,0,sizeof tcnt);
  double tot=0,totabs=0; u64 nn=1;
  for(int K=2;K<=Kmax;K++){
    double shellabs=0;
    for(;nn<=P3[K];nn++){
      int c=-1; for(int i=0;i<nc;i++) if(cid[i]==cls[nn]){c=i;break;}
      if(c<0){ if(nc<MAXC){ cid[nc]=cls[nn]; c=nc++; } }
      if(c>=0) cnt[c]++;
      for(int t=0;t<nt;t++) if(msk[nn]>>t&1) tcnt[t]++;
      if(nn%3==0) continue;
      double E=Hd(nn)-Hd(2*nn);
      i64 num=2*(i64)nn-D; if(num>0 && num%3==0){ u64 x=num/3; if(x%3) E-=Hd(x); }
      tot+=E; totabs+=fabs(E); shellabs+=fabs(E); if(c>=0) Sc[c]+=E;
      for(int t=0;t<nt;t++) if(msk[nn]>>t&1) St[t]+=E;
    }
    printf("K %2d  sumE %.8f (target -G/3=%.8f)  -3/G*sumE %.8f  shell|E| %.4e\n",K,tot,-G/3,-3/G*tot,shellabs);
    if(K>=Kmax-2){ printf("   classes:"); for(int i=0;i<nc;i++) printf(" [min %d: frac %.6f, -3/G*sumE %.6f]",cid[i],(double)cnt[i]/(double)P3[K],-3/G*Sc[i]); printf("\n");
    printf("   targets:"); for(int t=0;t<nt;t++){ printf(" [y=%llu: hitfrac %.6f, 3/G*(H(y)-sumE_tree) %.6f, 3H(y)/G %.6f]",(unsigned long long)tg[t],(double)tcnt[t]/(double)P3[K],3/G*(Hd(tg[t])-St[t]),3/G*Hd(tg[t])); } printf("\n"); }
    fflush(stdout);
  }
  return 0;
}
