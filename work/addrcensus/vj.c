// vj.c -- face-price forest at V J, exact integers (unsigned __int128), same rules as work/vjmap/engine.py
// (grammar G0: merged / helper path / fork), plus the interval flag of n-d24a9194de (grammar G1):
// a side is "settled" when some form on the forced orbit of a label of its explored component is <= B/324
// (324*a <= A and 324*s <= S), and a class is G1-paid when it is G0-paid or both sides are settled.
// Usage: vj ROW A0 S0 DMAX M DEXACT CAP OUTPREFIX [TIMECAP_s]
//   levels <= DEXACT are complete; deeper levels keep a uniform random subsample of at most CAP classes
//   (fixed LCG seed), and the reported R_d is count * sampling factor.
// Output: OUTPREFIX.levels.tsv (per depth counts), OUTPREFIX.open.tsv (open classes, depth >= 12),
//         OUTPREFIX.paid.tsv (closed classes below depth 12 excluded; residue, depth, status).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef unsigned __int128 u128;
typedef struct { u128 a, s; } form;
#define GUARD(a) do{ if((a)>>120){ fprintf(stderr,"overflow guard\n"); exit(3);} }while(0)
static form norm(u128 a, u128 s){ GUARD(s); while(!(s&1)){ GUARD(a); if(a&1){a=3*a+1; s=3*s;} a>>=1; s>>=1; } form f={a,s}; return f; }
static int bottom(u128 a, u128 s){ unsigned r=(unsigned)(a%288); if(s%288==0 && (r==244||r==82)) return 1; return s%144==0 && a%144==91; }
static u128 least(u128 s){ while(s%3==0) s=2*s/3; return s; }
static uint64_t hsh(u128 a, u128 s){ uint64_t x=(uint64_t)a*0x9E3779B97F4A7C15ULL ^ (uint64_t)(a>>64)*0xC2B2AE3D27D4EB4FULL ^ (uint64_t)s*0x165667B19E3779F9ULL ^ (uint64_t)(s>>64); x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; x^=x>>32; return x; }
// growable form set with stamps
typedef struct { form *k; uint32_t *st; uint32_t cap, stamp, n; form *list; uint32_t lcap; } fset;
static void fs_init(fset*h, uint32_t cap){ h->cap=cap; h->k=malloc(sizeof(form)*cap); h->st=calloc(cap,4); h->stamp=0; h->n=0; h->lcap=1024; h->list=malloc(sizeof(form)*h->lcap); }
static void fs_reset(fset*h){ h->stamp++; h->n=0; }
static void fs_grow(fset*h);
static int fs_find(fset*h, u128 a, u128 s){ uint32_t m=h->cap-1, i=(uint32_t)hsh(a,s)&m; while(h->st[i]==h->stamp){ if(h->k[i].a==a && h->k[i].s==s) return 1; i=(i+1)&m; } return 0; }
static int fs_add(fset*h, u128 a, u128 s){ // returns 1 if new
  if(2*(h->n+1) > h->cap) fs_grow(h);
  uint32_t m=h->cap-1, i=(uint32_t)hsh(a,s)&m; while(h->st[i]==h->stamp){ if(h->k[i].a==a && h->k[i].s==s) return 0; i=(i+1)&m; }
  h->st[i]=h->stamp; h->k[i].a=a; h->k[i].s=s;
  if(h->n==h->lcap){ h->lcap*=2; h->list=realloc(h->list,sizeof(form)*h->lcap); }
  h->list[h->n].a=a; h->list[h->n].s=s; h->n++; return 1; }
static void fs_grow(fset*h){ uint32_t n=h->n; free(h->k); free(h->st); h->cap*=2; h->k=malloc(sizeof(form)*h->cap); h->st=calloc(h->cap,4); h->stamp=1; h->n=0;
  uint32_t m=h->cap-1; for(uint32_t j=0;j<n;j++){ u128 a=h->list[j].a, s=h->list[j].s; uint32_t i=(uint32_t)hsh(a,s)&m; while(h->st[i]==h->stamp) i=(i+1)&m; h->st[i]=h->stamp; h->k[i].a=a; h->k[i].s=s; } h->n=n; }
static fset par[2], G[2];
static form *fk[2]; static uint32_t nfk[2], cfk[2];
static uint32_t qhead[2]; static int settled[2]; static uint32_t nnb[2];
typedef struct { u128 a, s; int j; } node;
static node stk[1<<16];
enum { MERGED=0, PAID=1, FORK=2, OPENX=3, OPENM=4 };
// expand label X on side sd; returns 1 if a path to the other side was found
static int expand(int sd, form X, u128 A, u128 S){
  int sp=0; stk[sp].a=X.a; stk[sp].s=X.s; stk[sp].j=0; sp++; u128 smax=9*S; int found=0;
  while(sp){
    node nd=stk[--sp]; u128 a=nd.a, s=nd.s; int j=nd.j; GUARD(a); GUARD(s);
    fs_add(&G[sd],a,s);
    if(324*a<=A && 324*s<=S) settled[sd]=1;
    if(j){
      if(s<=S && a<A && bottom(a,s)){ form Y=norm(9*a-1,9*s); nnb[sd]++; if(fs_add(&par[sd],Y.a,Y.s) && fs_find(&par[1-sd],Y.a,Y.s)) found=1; }
      if((a+1)%9==0 && s%9==0){ u128 c0=(a+1)/9, c1=s/9; if(c0>0 && c0<A && c1<=S && bottom(c0,c1)){ form Y=norm(c0,c1); nnb[sd]++; if(fs_add(&par[sd],Y.a,Y.s) && fs_find(&par[1-sd],Y.a,Y.s)) found=1; } }
    }
    if((a+1)%3==0 && s%3==0){ u128 w0=(a+1)/3, w1=s/3; if(w0>1){ if(nfk[sd]==cfk[sd]){ cfk[sd]*=2; fk[sd]=realloc(fk[sd],sizeof(form)*cfk[sd]); } fk[sd][nfk[sd]].a=w0; fk[sd][nfk[sd]].s=w1; nfk[sd]++; } }
    if(found) return 1;   // engine.py returns at the first joining neighbour
    if(least(2*s)<=smax){ stk[sp].a=2*a; stk[sp].s=2*s; stk[sp].j=j+1; sp++; }
    if(s%3==0 && (2*a-1)%3==0){ u128 b=(2*a-1)/3; if((b&1) && least(2*s/3)<=smax){ stk[sp].a=b; stk[sp].s=2*s/3; stk[sp].j=j+1; sp++; } }
  }
  return 0;
}
// returns status; flags: bit0 side0 settled, bit1 side1 settled, bit2 side0 bare, bit3 side1 bare
static int solve(u128 A, u128 S, int M, int *flags){
  form L0=norm(A,S), L1=norm(9*A-1,9*S); *flags=0;
  if(L0.a==L1.a && L0.s==L1.s) return MERGED;
  for(int i=0;i<2;i++){ fs_reset(&par[i]); fs_reset(&G[i]); nfk[i]=0; qhead[i]=0; settled[i]=0; nnb[i]=0; }
  fs_add(&par[0],L0.a,L0.s); fs_add(&par[1],L1.a,L1.s);
  uint32_t done[2]={0,0};
  while((qhead[0]<par[0].n && done[0]<(uint32_t)M) || (qhead[1]<par[1].n && done[1]<(uint32_t)M)){
    for(int sd=0;sd<2;sd++){
      if(!(qhead[sd]<par[sd].n) || done[sd]>=(uint32_t)M) continue;
      form X=par[sd].list[qhead[sd]++]; done[sd]++;
      if(expand(sd,X,A,S)) { *flags=(settled[0]?1:0)|(settled[1]?2:0); return PAID; }
    }
  }
  *flags=(settled[0]?1:0)|(settled[1]?2:0)|(nnb[0]==0?4:0)|(nnb[1]==0?8:0);
  for(int sd=0;sd<2;sd++) for(uint32_t i=0;i<nfk[sd];i++){
    u128 w0=fk[sd][i].a, w1=fk[sd][i].s;
    form Y1=norm(w0-1,w1); if(!fs_find(&par[1-sd],Y1.a,Y1.s)) continue;
    form Y2=norm(9*w0-1,9*w1); if(fs_find(&par[1-sd],Y2.a,Y2.s)) return FORK;
  }
  int exhausted = !(qhead[0]<par[0].n) || !(qhead[1]<par[1].n);
  return exhausted?OPENX:OPENM;
}
static void pr(FILE*f, u128 x){ char b[50]; int i=49; b[i]=0; if(!x) b[--i]='0'; while(x){ b[--i]='0'+(int)(x%10); x/=10; } fputs(b+i,f); }
typedef struct { uint64_t r; uint8_t g1; } cls;   // g1: an ancestor-or-self was closed by the interval flag
int main(int argc,char**argv){
  if(argc>=5 && !strcmp(argv[1],"list")){   // vj list A0 S0 M  < lines "depth residue"  -> depth residue status flags
    uint64_t A0=strtoull(argv[2],0,10), S0=strtoull(argv[3],0,10); int M=atoi(argv[4]); int d; unsigned long long r;
    static const char*nm[]={"merged","paid","fork","open-exhausted","open"};
    for(int i=0;i<2;i++){ fs_init(&par[i],1<<12); fs_init(&G[i],1<<16); cfk[i]=1<<14; fk[i]=malloc(sizeof(form)*cfk[i]); }
    while(scanf("%d %llu",&d,&r)==2){ u128 A=(u128)A0+(u128)S0*r, S=(u128)S0<<d; int fl2; int st=solve(A,S,M,&fl2);
      printf("%d\t%llu\t%s\t%d\n",d,r,nm[st],fl2); fflush(stdout); }
    return 0; }
  if(argc<9){ fprintf(stderr,"usage\n"); return 1; }
  const char*row=argv[1]; uint64_t A0=strtoull(argv[2],0,10), S0=strtoull(argv[3],0,10); int D=atoi(argv[4]), M=atoi(argv[5]), DX=atoi(argv[6]); long CAP=atol(argv[7]);
  double tcap = argc>9 ? atof(argv[9]) : 1e18; char fn[512];
  snprintf(fn,512,"%s.levels.tsv",argv[8]); FILE*fl=fopen(fn,"w");
  snprintf(fn,512,"%s.open.tsv",argv[8]); FILE*fo=fopen(fn,"w");
  snprintf(fn,512,"%s.paid.tsv",argv[8]); FILE*fp=fopen(fn,"w");
  fprintf(fl,"# row\tdepth\tclasses\tfactor\tmerged\tpaid\tfork\topen_exhausted\topen_M\topen_G0\topen_G1\tR_G0_est\tR_G1_est\tbothbare\tsec\n");
  fprintf(fo,"# row\tdepth\tresidue\tstatus\tflags(1=lower settled,2=upper settled,4=lower bare,8=upper bare)\tg1closed\n");
  fprintf(fp,"# row\tdepth\tresidue\tstatus\n");
  for(int i=0;i<2;i++){ fs_init(&par[i],1<<12); fs_init(&G[i],1<<16); cfk[i]=1<<14; fk[i]=malloc(sizeof(form)*cfk[i]); }
  cls *lev=malloc(sizeof(cls)); lev[0].r=0; lev[0].g1=0; size_t n=1; double factor=1.0; uint64_t rng=0x243F6A8885A308D3ULL; time_t t0=time(0);
  static const char*nm[]={"merged","paid","fork","open-exhausted","open"};
  for(int d=0;d<=D;d++){
    if(d>DX && (long)n>CAP){ // uniform subsample without replacement (partial Fisher-Yates)
      for(long i=0;i<CAP;i++){ rng=rng*6364136223846793005ULL+1442695040888963407ULL; size_t j=i+(size_t)((rng>>11)%(n-i)); cls t=lev[i]; lev[i]=lev[j]; lev[j]=t; }
      factor*= (double)n/CAP; n=CAP; }
    cls *nx=malloc(sizeof(cls)*(2*n+1)); size_t m=0; long cnt[5]={0,0,0,0,0}, g0=0,g1=0,bb=0;
    for(size_t i=0;i<n;i++){
      if(difftime(time(0),t0)>tcap){ fprintf(fl,"# time cap hit at depth %d class %zu\n",d,i); fclose(fl); fclose(fo); fclose(fp); return 0; }
      u128 A=(u128)A0+(u128)S0*lev[i].r, S=(u128)S0<<d; int fl2; int st=solve(A,S,M,&fl2); cnt[st]++;
      if(st>=OPENX){ int gc=lev[i].g1 || ((fl2&3)==3); g0++; if(!gc) g1++; if((fl2&12)==12) bb++;
        nx[m].r=lev[i].r; nx[m].g1=gc; m++; nx[m].r=lev[i].r+((uint64_t)1<<d); nx[m].g1=gc; m++;
        if(d>=12) fprintf(fo,"%s\t%d\t%llu\t%s\t%d\t%d\n",row,d,(unsigned long long)lev[i].r,nm[st],fl2,gc);
      } else if(d>=12 || 1) fprintf(fp,"%s\t%d\t%llu\t%s\n",row,d,(unsigned long long)lev[i].r,nm[st]);
    }
    fprintf(fl,"%s\t%d\t%zu\t%.6f\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\t%.0f\t%.0f\t%ld\t%.0f\n",row,d,n,factor,cnt[0],cnt[1],cnt[2],cnt[3],cnt[4],g0,g1,g0*factor,g1*factor,bb,difftime(time(0),t0));
    fflush(fl); fflush(fo); fflush(fp);
    free(lev); lev=nx; n=m; if(!n) break;
  }
  fclose(fl); fclose(fo); fclose(fp); (void)pr; return 0;
}
