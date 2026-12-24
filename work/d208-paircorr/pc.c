// pc.c (Dingus208): q-fold clustering of the Collatz cylinder pair E = {n mod M : n mod 2^k in u*A_k, n mod m^l in v*B_l}.
// For every point p of E (all of Z/M, M = 2^k m^l) c(p) = #(E ∩ [p, p+X)), X = 2^k; histogram of c gives
//   F_q = sum_p C(c(p)-1, q-1) = number of q-subsets of E of diameter < X   (F_2 = P/2, the pair correlation),
// compared with the Poisson value |E| lam^(q-1)/(q-1)!, lam = |E| X / M, and (q = 2) with the exact twist-average Pbar.
// usage: pc m k l fix|any du dv nchunks [energy]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int m_, k_, l_, anywin; static double SIG;
static u64 M3, M2, MM;
static int okwin(double lo,double hi){ return anywin ? (hi-lo<2.0) : (lo>-1.0 && hi<1.0); }
static u64 *A; static size_t nA; static u64 *B; static size_t nB, capB;
static int cmp64(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
static void genA(void){
  size_t cap=1<<16; A=malloc(cap*8); nA=0;
  for(u64 r=1;r<M2;r+=2){
    u64 y=r; int s=0,j=0; double lo=0,hi=0; int good=1;
    for(;;){ u64 t=(u64)m_*y+1; int e=__builtin_ctzll(t); if(s+e>k_-1) break; s+=e; y=t>>e; j++;
      double d=j*SIG-s; if(d<lo)lo=d; if(d>hi)hi=d; if(!okwin(lo,hi)){good=0;break;} }
    if(good){ if(nA==cap){cap*=2;A=realloc(A,cap*8);} A[nA++]=r; }
  }
}
static u64 inv2m;
static void dfsB(int i,int s,double lo,double hi,u64 z){
  if(i==l_){ if(nB==capB){capB*=2;B=realloc(B,capB*8);} B[nB++]=z; return; }
  u64 zz=((u128)m_*z+1)%M3; int e=0;
  for(;;){ e++; zz=(u128)zz*inv2m%M3; double d=(i+1)*SIG-(s+e); double nlo=d<lo?d:lo, nhi=d>hi?d:hi;
    if(!okwin(nlo,nhi)){ if(d<lo || (!anywin && d<=-1.0)) break; continue; }
    dfsB(i+1,s+e,nlo,nhi,zz); }
}
static u64 powmod(u64 b,u64 e,u64 mod){u64 r=1;b%=mod;while(e){if(e&1)r=(u128)r*b%mod;b=(u128)b*b%mod;e>>=1;}return r;}
static u64 invmod(u64 a,u64 mod){ // extended euclid
  __int128 t=0,nt=1,r=mod,nr=a%mod; while(nr){__int128 q=r/nr; __int128 x=t-q*nt;t=nt;nt=x; x=r-q*nr;r=nr;nr=x;} if(t<0)t+=mod; return (u64)t; }
// sum of squares of class sizes of S mod p^v, v=0..V
static void classsq(u64*S,size_t n,u64 p,int V,double*out){
  u64*tmp=malloc(n*8); u64 pv=1;
  for(int v=0;v<=V;v++){ for(size_t i=0;i<n;i++)tmp[i]=S[i]%pv; qsort(tmp,n,8,cmp64);
    double acc=0; size_t i=0; while(i<n){size_t j=i; while(j<n&&tmp[j]==tmp[i])j++; acc+=(double)(j-i)*(double)(j-i); i=j;} out[v]=acc; pv*=p; }
  free(tmp);
}
static void radix(u64*a,u64*b,size_t n,int bits){
  for(int sh=0;sh<bits;sh+=11){ size_t cnt[2049]; memset(cnt,0,sizeof cnt);
    for(size_t i=0;i<n;i++)cnt[((a[i]>>sh)&2047)+1]++; for(int i=0;i<2048;i++)cnt[i+1]+=cnt[i];
    for(size_t i=0;i<n;i++)b[cnt[(a[i]>>sh)&2047]++]=a[i]; memcpy(a,b,n*8); }
}
static size_t lb(u64*a,size_t n,u64 x){size_t lo=0,hi=n;while(lo<hi){size_t mid=(lo+hi)/2;if(a[mid]<x)lo=mid+1;else hi=mid;}return lo;}
int main(int argc,char**argv){
  if(argc<8){fprintf(stderr,"usage: pc m k l fix|any du dv nchunks [energy]\n");return 1;}
  m_=atoi(argv[1]);k_=atoi(argv[2]);l_=atoi(argv[3]);anywin=!strcmp(argv[4],"any");
  u64 du=strtoull(argv[5],0,10),dv=strtoull(argv[6],0,10); int nch=atoi(argv[7]); int energy=argc>8&&!strcmp(argv[8],"energy");
  SIG=log2((double)m_); M2=1ULL<<k_; M3=1; for(int i=0;i<l_;i++)M3*=m_; MM=M2*M3; u64 X=M2;
  genA(); inv2m=invmod(2,M3); capB=1<<16; B=malloc(capB*8); nB=0; dfsB(0,0,0,0,0);
  qsort(B,nB,8,cmp64); { size_t w=0; for(size_t i=0;i<nB;i++) if(i==0||B[i]!=B[i-1]) B[w++]=B[i]; nB=w; }
  for(size_t i=0;i<nA;i++)A[i]=(u128)A[i]*du%M2; for(size_t i=0;i<nB;i++)B[i]=(u128)B[i]*dv%M3;
  double nE=(double)nA*(double)nB, lam=nE*(double)X/(double)MM;
  printf("m=%d k=%d l=%d win=%s twist=(%llu,%llu) |A|=%zu |B|=%zu |E|=%.0f M=%llu X=%llu lam=%.6f\n",m_,k_,l_,argv[4],du,dv,nA,nB,nE,MM,X,lam);
  // exact twist-average Pbar = sum_{0<|e|<X} R_A(v2 e) R_B(vm e)
  double SA[70],SB[70]; classsq(A,nA,2,k_,SA); classsq(B,nB,m_,l_,SB);
  double Pbar=0; { // count of e in [1,X-1] with exact valuations (v,w)
    for(int v=0;v<k_;v++){ double RA=(SA[v]-SA[v+1])/(double)(M2>>(v+1));
      u64 pw=1; for(int w=0;w<=l_;w++){ double RB; u64 cls;
        if(w<l_){ cls=M3/pw/m_*(m_-1); RB=(SB[w]-SB[w+1])/(double)cls; } else { RB=SB[l_]; }
        // #e in [1,X-1], 2^v m^w | e, exact: inclusion-exclusion
        u64 q0=(1ULL<<v), c00=0; if((u128)q0*pw<=X-1){ u128 Q=(u128)q0*pw; u64 n00=(u64)((X-1)/Q); u64 n10=(u64)((X-1)/(Q*2)); u64 n01=(u64)((X-1)/(Q*m_)); u64 n11=(u64)((X-1)/(Q*2*m_)); c00=n00-n10-n01+n11; }
        Pbar+=2.0*(double)c00*RA*RB; if((u128)pw*m_>X) break; pw*=m_; } } }
  printf("Poisson P = 2X|E|^2/M = %.6e   twist-average Pbar = %.6e\n",2.0*nE*lam,Pbar);
  if(energy){ // direct arrays: r_A, r_B, P = sum r_A r_B over 0<|d|<X ; additive energies
    uint32_t*rA=calloc(M2,4),*rB=calloc(M3,4);
    for(size_t i=0;i<nA;i++)for(size_t j=0;j<nA;j++)rA[(A[i]-A[j])&(M2-1)]++;
    for(size_t i=0;i<nB;i++)for(size_t j=0;j<nB;j++){u64 d=A?0:0; d=B[i]>=B[j]?B[i]-B[j]:B[i]+M3-B[j]; rB[d]++;}
    double EA=0,EB=0; uint32_t mxA[70]; memset(mxA,0,sizeof mxA); uint32_t mxB[70]; memset(mxB,0,sizeof mxB);
    for(u64 d=0;d<M2;d++){EA+=(double)rA[d]*rA[d]; if(d){int v=__builtin_ctzll(d); if(rA[d]>mxA[v])mxA[v]=rA[d];}}
    for(u64 d=0;d<M3;d++){EB+=(double)rB[d]*rB[d]; if(d){int w=0;u64 t=d;while(t%m_==0){t/=m_;w++;} if(rB[d]>mxB[w])mxB[w]=rB[d];}}
    double P=0,PA2=0,PB2=0; for(u64 d=1;d<X;d++){ double x=(double)rA[d&(M2-1)]*(double)rB[d%M3]; double y=(double)rA[(M2-d)&(M2-1)]*(double)rB[(M3-d%M3)%M3]; P+=x+y;
      PA2+=2.0*(double)rA[d&(M2-1)]*rA[d&(M2-1)]; PB2+=(double)rB[d%M3]*rB[d%M3]+(double)rB[(M3-d%M3)%M3]*rB[(M3-d%M3)%M3]; }
    printf("ENERGY E(A)=%.6e =|A|^%.4f  E(B)=%.6e =|B|^%.4f\n",EA,log(EA)/log((double)nA),EB,log(EB)/log((double)nB));
    printf("ARRAY P=%.0f  CauchySchwarz bound sqrt(sumA2*sumB2)=%.6e  trivial 2|A|^2|B|=%.6e\n",P,sqrt(PA2*PB2),2.0*nA*(double)nA*nB);
    printf("max r_A(d)/|A| by v2(d)=0..7:"); for(int v=0;v<8;v++)printf(" %.4f",mxA[v]/(double)nA); printf("\nmax r_B(d)/|B| by v_m(d)=0..5:"); for(int w=0;w<6;w++)printf(" %.4f",mxB[w]/(double)nB); printf("\n");
    free(rA);free(rB);
  }
  if(nch<=0) return 0;
  u64 alpha=(u128)M3*invmod(M3%M2,M2)%MM, beta=(u128)M2*invmod(M2%M3,M3)%MM;
  u64*ta=malloc(nA*8),*tb=malloc(nB*8); for(size_t i=0;i<nA;i++)ta[i]=(u128)A[i]*alpha%MM; for(size_t j=0;j<nB;j++)tb[j]=(u128)B[j]*beta%MM;
  qsort(tb,nB,8,cmp64);
  size_t HN=1<<16; u64*hist=calloc(HN,8); u64 maxc=0; u64 chunk=MM/nch+1; size_t cap=(size_t)(nE/nch*1.3)+ (1<<20); u64*pts=malloc(cap*8),*buf=malloc(cap*8);
  u64 org[3]={0,0,0};
  for(int c=0;c<nch;c++){ u64 lo=(u64)c*chunk, hi=lo+chunk; if(hi>MM)hi=MM; if(lo>=MM)break; size_t n=0;
    // emit points in [lo, hi+X): pieces [lo, min(hi+X,MM)) and wrap [0, hi+X-MM) (+MM)
    u64 e1=hi+X<MM?hi+X:MM; u64 wrap=hi+X>MM?hi+X-MM:0;
    for(size_t i=0;i<nA;i++){ u64 t=ta[i];
      for(int piece=0;piece<2;piece++){ u64 L,R,add; if(piece==0){L=lo;R=e1;add=0;} else { if(!wrap)break; L=0;R=wrap;add=MM; }
        // need tb in [L-t, R-t) mod MM
        u64 l1=(u64)(((u128)L+MM-t)%MM), len=R-L; u64 r1=l1+len; // may exceed MM
        size_t j0=lb(tb,nB,l1), j1=lb(tb,nB,r1<MM?r1:MM);
        if(n+(j1-j0)+nB>cap){cap=cap*3/2+nB;pts=realloc(pts,cap*8);buf=realloc(buf,cap*8);}
        for(size_t j=j0;j<j1;j++){u128 xx=(u128)t+tb[j]; if(xx>=MM)xx-=MM; u64 x=(u64)xx; pts[n++]=add?x+(MM-lo):x-lo;}
        if(r1>MM){ size_t j2=lb(tb,nB,r1-MM); for(size_t j=0;j<j2;j++){u128 xx=(u128)t+tb[j]; if(xx>=MM)xx-=MM; u64 x=(u64)xx; pts[n++]=add?x+(MM-lo):x-lo;} }
      } }
    int bits=1; while(((hi-lo+X)>>bits)) bits++; radix(pts,buf,n,bits);
    size_t j=0; for(size_t i=0;i<n&&pts[i]<hi-lo;i++){ if(j<i)j=i; while(j<n&&pts[j]<pts[i]+X)j++; u64 cc=j-i; if(getenv("PCSHOW")&&cc>=(u64)atoi(getenv("PCSHOW")))printf("CL %llu c=%llu span=%llu\n",pts[i]+lo,cc,pts[j-1]-pts[i]); if(cc>=HN){fprintf(stderr,"hist overflow\n");return 2;} hist[cc]++; if(cc>maxc)maxc=cc; }
    if(c==0){ for(size_t i=0;i<n&&pts[i]<4*X;i++){ if(pts[i]<X)org[0]++; else if(pts[i]<2*X)org[1]++; else org[2]++; } }
  }
  u64 tot=0; for(u64 c=1;c<=maxc;c++)tot+=hist[c];
  printf("points swept %llu (|E| %.0f)  origin counts [0,X) %llu [X,2X) %llu [2X,4X) %llu\n",tot,nE,org[0],org[1],org[2]);
  printf("q  F_q                 Poisson             ratio\n");
  for(int q=2;q<=12;q++){ long double F=0; for(u64 c=q;c<=maxc;c++){ long double bin=1; for(int t=1;t<=q-1;t++) bin=bin*(long double)(c-t)/(long double)t; F+=bin*(long double)hist[c]; }
    long double pois=nE; for(int t=1;t<=q-1;t++) pois*=lam/t; printf("%d  %.8Le  %.8Le  %.5Lf\n",q,F,pois,F/pois); if(q==2) printf("   P = 2F_2 = %.0Lf   P/Pbar = %.6Lf  P/Poisson = %.6Lf\n",2*F,2*F/Pbar,2*F/(2.0L*nE*lam)); }
  printf("max_t N(t) = %llu\nhist c: observed vs Poisson |E|*P(1+Pois=c):\n",maxc);
  { double pm=exp(-lam); for(u64 c=1;c<=maxc+2;c++){ printf("  %llu %llu %.3e\n",c,c<HN?hist[c]:0,nE*pm); pm*=lam/c; } }
  return 0;
}
