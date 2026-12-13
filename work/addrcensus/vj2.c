// vj2.c -- fast version of vj.c (same rules, same statuses): constants in uint64 (overflow-guarded), slopes kept
// as exponents 2^e 3^m, fork candidates tested at the end by direct normalisation.  vj.c is the reference.
// Rules = work/vjmap/engine.py (grammar G0: merged / helper path / fork; helpers = Bottom forms c0 + c1 z,
// 0 < c0 < A, c1 <= S), plus the interval flag of n-d24a9194de (G1): a side is settled when a form on the forced
// orbit of a label of its explored component is <= B/324 (324 a <= A and 324 s <= S); G1-closed = G0-closed or
// both sides settled (at the class or an ancestor).
// Usage: vj2 ROW A0 S0 DMAX M DEXACT CAP OUTPREFIX [TIMECAP_s]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
typedef struct { u64 a; int m; } lab;
#define GUARD(a) do{ if((a)>>61){ fprintf(stderr,"overflow guard\n"); exit(3);} }while(0)
static inline lab norm(u64 a, int e, int m){ while(e--){ if(a&1){ GUARD(a); a=3*a+1; m++; } a>>=1; } lab l={a,m}; return l; }
static inline int bottomr(u64 a, int e, int m){ if(m<2) return 0; unsigned r=(unsigned)(a%288); if(e>=5 && (r==244||r==82)) return 1; return e>=4 && a%144==91; }
static inline u64 hsh(u64 a, int m){ u64 x=a*0x9E3779B97F4A7C15ULL ^ ((u64)m*0xC2B2AE3D27D4EB4FULL); x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; x^=x>>32; return x; }
typedef struct { lab *k; uint32_t *st; uint32_t cap, stamp, n; lab *list; uint32_t lcap; } lset;
static void ls_init(lset*h, uint32_t cap){ h->cap=cap; h->k=malloc(sizeof(lab)*cap); h->st=calloc(cap,4); h->stamp=0; h->n=0; h->lcap=1024; h->list=malloc(sizeof(lab)*h->lcap); }
static void ls_reset(lset*h){ h->stamp++; h->n=0; }
static int ls_find(lset*h, lab x){ uint32_t msk=h->cap-1, i=(uint32_t)hsh(x.a,x.m)&msk; while(h->st[i]==h->stamp){ if(h->k[i].a==x.a && h->k[i].m==x.m) return 1; i=(i+1)&msk; } return 0; }
static void ls_grow(lset*h){ uint32_t n=h->n; free(h->k); free(h->st); h->cap*=2; h->k=malloc(sizeof(lab)*h->cap); h->st=calloc(h->cap,4); h->stamp=1;
  uint32_t msk=h->cap-1; for(uint32_t j=0;j<n;j++){ lab x=h->list[j]; uint32_t i=(uint32_t)hsh(x.a,x.m)&msk; while(h->st[i]==h->stamp) i=(i+1)&msk; h->st[i]=h->stamp; h->k[i]=x; } }
static int ls_add(lset*h, lab x){ if(2*(h->n+1)>h->cap) ls_grow(h);
  uint32_t msk=h->cap-1, i=(uint32_t)hsh(x.a,x.m)&msk; while(h->st[i]==h->stamp){ if(h->k[i].a==x.a && h->k[i].m==x.m) return 0; i=(i+1)&msk; }
  h->st[i]=h->stamp; h->k[i]=x; if(h->n==h->lcap){ h->lcap*=2; h->list=realloc(h->list,sizeof(lab)*h->lcap); } h->list[h->n++]=x; return 1; }
static lset par[2];
typedef struct { u64 w; int e, m; } fkc;
static fkc *fk[2]; static uint32_t nfk[2], cfk[2]; static uint32_t qhead[2]; static int settled[2]; static uint32_t nnb[2];
typedef struct { u64 a; int e, m; } node; static node stk[1<<12];
static int Lmax, eS[80], eS324[80]; static u64 Acur; static u128 Scur;   // eS[m] = max e with 2^e 3^m <= S (or -1)
static void setS(u128 S){ Scur=S; u128 t=9*S; Lmax=-1; while(t){ Lmax++; t>>=1; }
  u128 p=1; for(int m=0;m<80;m++){ int e=-1; if(p<=S){ u128 q=S/p; while(q){ e++; q>>=1; } } eS[m]=e; if(p<= (~(u128)0)/3) p*=3; else p=~(u128)0; }
  for(int m=0;m<80;m++){ // 324 * 2^e 3^m <= S  <=> 2^(e+2) 3^(m+4) <= S
    eS324[m] = (m+4<80 && eS[m+4]>=2) ? eS[m+4]-2 : -1; } }
enum { MERGED=0, PAID=1, FORK=2, OPENX=3, OPENM=4 };
static int expand(int sd, lab X){
  int sp=0; stk[sp].a=X.a; stk[sp].e=0; stk[sp].m=X.m; sp++; u64 A=Acur; int found=0;
  while(sp){
    node nd=stk[--sp]; u64 a=nd.a; int e=nd.e, m=nd.m;
    if(e<=eS324[m] && (u128)324*a<=A) settled[sd]=1;
    if(e){
      if(e<=eS[m] && a<A && bottomr(a,e,m)){ GUARD(a); lab Y=norm(9*a-1,e,m+2); nnb[sd]++; if(ls_add(&par[sd],Y) && ls_find(&par[1-sd],Y)) found=1; }
      if(m>=2 && (a+1)%9==0){ u64 c0=(a+1)/9; if(c0>0 && c0<A && e<=eS[m-2] && bottomr(c0,e,m-2)){ lab Y=norm(c0,e,m-2); nnb[sd]++; if(ls_add(&par[sd],Y) && ls_find(&par[1-sd],Y)) found=1; } }
    }
    if(m>=1 && (a+1)%3==0){ u64 w0=(a+1)/3; if(w0>1){ if(nfk[sd]==cfk[sd]){ cfk[sd]*=2; fk[sd]=realloc(fk[sd],sizeof(fkc)*cfk[sd]); } fkc c={w0,e,m-1}; fk[sd][nfk[sd]++]=c; } }
    if(found) return 1;
    if(e+1+m<=Lmax){ GUARD(a); stk[sp].a=2*a; stk[sp].e=e+1; stk[sp].m=m; sp++; }
    if(m>=1 && (2*a-1)%3==0){ u64 b=(2*a-1)/3; if((b&1) && e+m<=Lmax){ stk[sp].a=b; stk[sp].e=e+1; stk[sp].m=m-1; sp++; } }
  }
  return 0;
}
static int solve(u64 A, int e0, int M, int *flags){   // class B = A + 2^e0 * 9 * z
  Acur=A; GUARD(9*A); lab L0=norm(A,e0,2), L1=norm(9*A-1,e0,4); *flags=0;
  if(L0.a==L1.a && L0.m==L1.m) return MERGED;
  for(int i=0;i<2;i++){ ls_reset(&par[i]); nfk[i]=0; qhead[i]=0; settled[i]=0; nnb[i]=0; }
  ls_add(&par[0],L0); ls_add(&par[1],L1); uint32_t done[2]={0,0};
  while((qhead[0]<par[0].n && done[0]<(uint32_t)M) || (qhead[1]<par[1].n && done[1]<(uint32_t)M)){
    for(int sd=0;sd<2;sd++){
      if(!(qhead[sd]<par[sd].n) || done[sd]>=(uint32_t)M) continue;
      lab X=par[sd].list[qhead[sd]++]; done[sd]++;
      if(expand(sd,X)){ *flags=(settled[0]?1:0)|(settled[1]?2:0); return PAID; }
    }
  }
  *flags=(settled[0]?1:0)|(settled[1]?2:0)|(nnb[0]==0?4:0)|(nnb[1]==0?8:0);
  for(int sd=0;sd<2;sd++) for(uint32_t i=0;i<nfk[sd];i++){
    fkc c=fk[sd][i]; lab Y1=norm(c.w-1,c.e,c.m); if(!ls_find(&par[1-sd],Y1)) continue;
    GUARD(c.w); lab Y2=norm(9*c.w-1,c.e,c.m+2); if(ls_find(&par[1-sd],Y2)) return FORK;
  }
  int exhausted = !(qhead[0]<par[0].n) || !(qhead[1]<par[1].n);
  return exhausted?OPENX:OPENM;
}
typedef struct { u64 r; uint8_t g1; } cls;
int main(int argc,char**argv){
  if(argc<9){ fprintf(stderr,"usage\n"); return 1; }
  const char*row=argv[1]; u64 A0=strtoull(argv[2],0,10), S0=strtoull(argv[3],0,10); int D=atoi(argv[4]), M=atoi(argv[5]), DX=atoi(argv[6]); long CAP=atol(argv[7]);
  double tcap = argc>9 ? atof(argv[9]) : 1e18; char fn[512];
  int e00=0; { u64 t=S0; while(!(t&1)){ t>>=1; e00++; } if(t!=9){ fprintf(stderr,"S0 must be 9*2^k\n"); return 1; } }
  snprintf(fn,512,"%s.levels.tsv",argv[8]); FILE*fl=fopen(fn,"w");
  snprintf(fn,512,"%s.open.tsv",argv[8]); FILE*fo=fopen(fn,"w");
  snprintf(fn,512,"%s.paid.tsv",argv[8]); FILE*fp=fopen(fn,"w");
  fprintf(fl,"# row\tdepth\tclasses\tfactor\tmerged\tpaid\tfork\topen_exhausted\topen_M\topen_G0\topen_G1\tR_G0_est\tR_G1_est\tbothbare\tsec\n");
  fprintf(fo,"# row\tdepth\tresidue\tstatus\tflags(1=lower settled,2=upper settled,4=lower bare,8=upper bare)\tg1closed\n");
  fprintf(fp,"# row\tdepth\tresidue\tstatus\n");
  for(int i=0;i<2;i++){ ls_init(&par[i],1<<12); cfk[i]=1<<14; fk[i]=malloc(sizeof(fkc)*cfk[i]); }
  cls *lev=malloc(sizeof(cls)); lev[0].r=0; lev[0].g1=0; size_t n=1; double factor=1.0; u64 rng=0x243F6A8885A308D3ULL; time_t t0=time(0);
  static const char*nm[]={"merged","paid","fork","open-exhausted","open"};
  for(int d=0;d<=D;d++){
    if(d>DX && (long)n>CAP){
      for(long i=0;i<CAP;i++){ rng=rng*6364136223846793005ULL+1442695040888963407ULL; size_t j=i+(size_t)((rng>>11)%(n-i)); cls t=lev[i]; lev[i]=lev[j]; lev[j]=t; }
      factor*=(double)n/CAP; n=CAP; }
    setS((u128)S0<<d);
    cls *nx=malloc(sizeof(cls)*(2*n+1)); size_t m=0; long cnt[5]={0,0,0,0,0}, g0=0,g1=0,bb=0;
    for(size_t i=0;i<n;i++){
      if(difftime(time(0),t0)>tcap){ fprintf(fl,"# time cap hit at depth %d class %zu of %zu\n",d,i,n); fclose(fl); fclose(fo); fclose(fp); return 0; }
      u64 A=A0+S0*lev[i].r; int fl2; int st=solve(A,e00+d,M,&fl2); cnt[st]++;
      if(st>=OPENX){ int gc=lev[i].g1 || ((fl2&3)==3); g0++; if(!gc) g1++; if((fl2&12)==12) bb++;
        nx[m].r=lev[i].r; nx[m].g1=gc; m++; nx[m].r=lev[i].r+((u64)1<<d); nx[m].g1=gc; m++;
        if(d>=12) fprintf(fo,"%s\t%d\t%llu\t%s\t%d\t%d\n",row,d,(unsigned long long)lev[i].r,nm[st],fl2,gc);
      } else fprintf(fp,"%s\t%d\t%llu\t%s\n",row,d,(unsigned long long)lev[i].r,nm[st]);
    }
    fprintf(fl,"%s\t%d\t%zu\t%.6f\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\t%.0f\t%.0f\t%ld\t%.0f\n",row,d,n,factor,cnt[0],cnt[1],cnt[2],cnt[3],cnt[4],g0,g1,g0*factor,g1*factor,bb,difftime(time(0),t0));
    fflush(fl); fflush(fo); fflush(fp);
    free(lev); lev=nx; n=m; if(!n) break;
  }
  fclose(fl); fclose(fo); fclose(fp); return 0;
}
