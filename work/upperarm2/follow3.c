// follow.c -- Pandoro56, backlog #123.  Cap-free version of work/addrcensus/vj2.c (same grammar G0: merged / helper
// path / fork; helpers = Bottom forms c0 + c1 z with 0 < c0 < A, c1 <= S; labels = normal forms), with
//  * no label cap (M = infinity: both components are explored to exhaustion; they are finite since helpers are),
//  * constants in unsigned 128 bits (overflow guard at 2^125), so deeper classes can be followed,
//  * per class: sizes of both components, which side exhausted first, and for a paid class the meeting label,
//    the hop count and the order of discovery (labels expanded when the meeting was found).
// The search itself is vj2.c's solve() line for line apart from the types and the cap.
// Mode "follow": for a concrete integer B = A0 + S0*r (r any natural number) and depths d = D0..D1, solve the
// census class of B at depth d (residue r mod 2^d) and stop at the first closed depth.
// stdin lines: ROW A0 S0 R D0 D1 TAG ; stdout one line per (integer, depth) solved.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
typedef struct { u128 a; int m; } lab;
#define GUARD(a) do{ if((a)>>125){ overflow=1; return 0; } }while(0)
static int overflow;
static lab norm(u128 a, int e, int m){ while(e--){ if(a&1){ if(a>>125){ overflow=1; } a=3*a+1; m++; } a>>=1; } lab l={a,m}; return l; }
static inline int bottomr(u128 a, int e, int m){ if(m<2) return 0; unsigned r=(unsigned)(a%288); if(e>=5 && (r==244||r==82)) return 1; return e>=4 && a%144==91; }
static inline u64 hsh(u128 a, int m){ u64 x=((u64)a ^ (u64)(a>>64)*0x94D049BB133111EBULL)*0x9E3779B97F4A7C15ULL ^ ((u64)m*0xC2B2AE3D27D4EB4FULL); x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; x^=x>>32; return x; }
typedef struct { lab *k; uint32_t *st; uint32_t cap, stamp, n; lab *list; uint32_t lcap; } lset;
static void ls_init(lset*h, uint32_t cap){ h->cap=cap; h->k=malloc(sizeof(lab)*cap); h->st=calloc(cap,4); h->stamp=0; h->n=0; h->lcap=1024; h->list=malloc(sizeof(lab)*h->lcap); }
static void ls_reset(lset*h){ h->stamp++; h->n=0; }
static int ls_find(lset*h, lab x){ uint32_t msk=h->cap-1, i=(uint32_t)hsh(x.a,x.m)&msk; while(h->st[i]==h->stamp){ if(h->k[i].a==x.a && h->k[i].m==x.m) return 1; i=(i+1)&msk; } return 0; }
static void ls_grow(lset*h){ uint32_t n=h->n; free(h->k); free(h->st); h->cap*=2; h->k=malloc(sizeof(lab)*h->cap); h->st=calloc(h->cap,4); h->stamp=1;
  uint32_t msk=h->cap-1; for(uint32_t j=0;j<n;j++){ lab x=h->list[j]; uint32_t i=(uint32_t)hsh(x.a,x.m)&msk; while(h->st[i]==h->stamp) i=(i+1)&msk; h->st[i]=h->stamp; h->k[i]=x; } }
static int ls_add(lset*h, lab x){ if(2*(h->n+1)>h->cap) ls_grow(h);
  uint32_t msk=h->cap-1, i=(uint32_t)hsh(x.a,x.m)&msk; while(h->st[i]==h->stamp){ if(h->k[i].a==x.a && h->k[i].m==x.m) return 0; i=(i+1)&msk; }
  h->st[i]=h->stamp; h->k[i]=x; if(h->n==h->lcap){ h->lcap*=2; h->list=realloc(h->list,sizeof(lab)*h->lcap); } h->list[h->n++]=x; return 1; }
typedef struct { lset s[2]; uint16_t *hop[2]; uint32_t hcap[2]; uint32_t qh[2]; } comp;
static comp C0, C1;  // C0: main pair (B, 9B-1); C1: auxiliary connectivity tests for fork candidates
typedef struct { u128 w; int e, m, sd; } fkc;
static fkc *fk; static uint32_t nfk, cfk; static int fkon;
typedef struct { u128 a; int e, m; } node; static node stk[1<<14];
static int Lmax, eS[90]; static u128 Acur; static lab meetY; static int meetH[2]; static long nodes;
static void setS(u128 S){ u128 t=9*S; Lmax=-1; while(t){ Lmax++; t>>=1; }
  u128 p=1; for(int m=0;m<90;m++){ int e=-1; if(p<=S){ u128 q=S/p; while(q){ e++; q>>=1; } } eS[m]=e; if(p<= (~(u128)0)/3) p*=3; else p=~(u128)0; } }
enum { MERGED=0, PAID=1, FORK=2, OPENX=3, OPENCAP=4, OVER=5 };
static int cidx(lset*h, lab x){ uint32_t msk=h->cap-1, i=(uint32_t)hsh(x.a,x.m)&msk; while(h->st[i]==h->stamp){ if(h->k[i].a==x.a && h->k[i].m==x.m){ for(uint32_t j=0;j<h->n;j++) if(h->list[j].a==x.a&&h->list[j].m==x.m) return (int)j; } i=(i+1)&msk; } return -1; }
static void cadd(comp*c, int sd, lab Y, int hp, int *found){
  if(ls_add(&c->s[sd],Y)){ uint32_t n=c->s[sd].n; if(n>c->hcap[sd]){ c->hcap[sd]=2*n; c->hop[sd]=realloc(c->hop[sd],2*c->hcap[sd]); } c->hop[sd][n-1]=(uint16_t)hp;
    if(!*found && ls_find(&c->s[1-sd],Y)){ *found=1; meetY=Y; meetH[sd]=hp; meetH[1-sd]=c->hop[1-sd][cidx(&c->s[1-sd],Y)]; } } }
static int expand(comp*c, int sd, lab X, int hp){
  int sp=0; stk[sp].a=X.a; stk[sp].e=0; stk[sp].m=X.m; sp++; u128 A=Acur; int found=0;
  while(sp){
    node nd=stk[--sp]; u128 a=nd.a; int e=nd.e, m=nd.m; nodes++;
    if(e){
      if(e<=eS[m] && a<A && bottomr(a,e,m)){ GUARD(a); lab Y=norm(9*a-1,e,m+2); cadd(c,sd,Y,hp+1,&found); }
      if(m>=2 && (a+1)%9==0){ u128 c0=(a+1)/9; if(c0>0 && c0<A && e<=eS[m-2] && bottomr(c0,e,m-2)){ lab Y=norm(c0,e,m-2); cadd(c,sd,Y,hp+1,&found); } }
    }
    if(fkon && m>=1 && (a+1)%3==0){ u128 w0=(a+1)/3; if(w0>1){ if(nfk==cfk){ cfk*=2; fk=realloc(fk,sizeof(fkc)*cfk); } fkc q={w0,e,m-1,sd}; fk[nfk++]=q; } }
    if(found) return 1;
    if(e+1+m<=Lmax){ GUARD(a); stk[sp].a=2*a; stk[sp].e=e+1; stk[sp].m=m; sp++; }
    if(m>=1 && (2*a-1)%3==0){ u128 b=(2*a-1)/3; if((b&1) && e+m<=Lmax){ stk[sp].a=b; stk[sp].e=e+1; stk[sp].m=m-1; sp++; } }
    if(sp>=(1<<14)-2){ overflow=1; return 0; }
  }
  return 0;
}
static void cinit(comp*c){ for(int i=0;i<2;i++){ ls_init(&c->s[i],1<<12); c->hcap[i]=1<<12; c->hop[i]=malloc(2*c->hcap[i]); } }
// alternate BFS from X (side 0) and Y (side 1) until they meet (1), one side is exhausted (0) or cap labels (-1).
// fork candidates are recorded (fkon) only for side fside (-1: none).  Exact: if one side is exhausted without a
// meeting, the two labels lie in different components of the (finite) helper graph.
static uint32_t xdone[2]; static int exside;
static clock_t DEADLINE; static int late(void){ return clock()>DEADLINE; }
static uint32_t cx[2]; static int cex;
static int connect(comp*c, lab X, lab Y, long cap, int fside){
  for(int i=0;i<2;i++){ ls_reset(&c->s[i]); c->qh[i]=0; cx[i]=0; }
  int f=0; cadd(c,0,X,0,&f); cadd(c,1,Y,0,&f); if(f) return 1; cex=-1;
  for(;;){
    for(int sd=0;sd<2;sd++){
      if(!(c->qh[sd]<c->s[sd].n)){ cex=sd; return 0; }
      if((long)(cx[0]+cx[1])>=cap || (((cx[0]+cx[1])&63)==0 && late())) return -1;
      uint32_t q=c->qh[sd]++; lab Z=c->s[sd].list[q]; cx[sd]++;
      fkon=(sd==fside);
      int r=expand(c,sd,Z,c->hop[sd][q]); fkon=0; if(overflow) return -2;
      if(r) return 1;
    }
  }
}
static lset Cin[2], Cout[2], Cund[2]; static long AUXCAP=20000; static long auxlab;
static int member(lab Y, int o, lab Lo, int *und){ if(ls_find(&C0.s[o],Y)||ls_find(&Cin[o],Y)) return 1; if(ls_find(&Cout[o],Y)) return 0; if(ls_find(&Cund[o],Y)){ *und=1; return 0; }
  int t=connect(&C1,Y,Lo,AUXCAP,-1); auxlab+=cx[0]+cx[1]; if(t==1){ ls_add(&Cin[o],Y); return 1; } if(t==0){ ls_add(&Cout[o],Y); return 0; } ls_add(&Cund[o],Y); *und=1; return 0; }
static long CAP=2000000; static uint32_t BIGX=5000; static int bigdone;
static int solve(u128 A, int e0){
  Acur=A; overflow=0; nodes=0; auxlab=0; lab L[2]; L[0]=norm(A,e0,2); L[1]=norm(9*A-1,e0,4);
  if(L[0].a==L[1].a && L[0].m==L[1].m){ meetY=L[0]; meetH[0]=meetH[1]=0; xdone[0]=xdone[1]=0; exside=-1; return MERGED; }
  nfk=0; for(int i=0;i<2;i++){ ls_reset(&Cin[i]); ls_reset(&Cout[i]); ls_reset(&Cund[i]); }
  // record fork candidates on both sides: run with fkon for every expansion
  int r; { for(int i=0;i<2;i++){ ls_reset(&C0.s[i]); C0.qh[i]=0; xdone[i]=0; } int f=0; cadd(&C0,0,L[0],0,&f); cadd(&C0,1,L[1],0,&f); exside=-1; r=-1;
    for(;r==-1;){ for(int sd=0;sd<2;sd++){ if(!(C0.qh[sd]<C0.s[sd].n)){ exside=sd; r=0; break; } if((long)(xdone[0]+xdone[1])>=CAP || (((xdone[0]+xdone[1])&63)==0 && late())){ r=-3; break; }
        uint32_t q=C0.qh[sd]++; lab Z=C0.s[sd].list[q]; xdone[sd]++; fkon=1; int e=expand(&C0,sd,Z,C0.hop[sd][q]); fkon=0;
        if(overflow) return OVER; if(e){ r=1; break; } } } }
  if(r==1) return PAID;
  if(r==0){ int b=1-exside; while(C0.qh[b]<C0.s[b].n && xdone[b]<BIGX && !late()){ uint32_t q=C0.qh[b]++; lab Z=C0.s[b].list[q]; xdone[b]++; fkon=1; expand(&C0,b,Z,C0.hop[b][q]); fkon=0; if(overflow) return OVER; }
    bigdone = !(C0.qh[b]<C0.s[b].n); }
  // forks: candidate w found while expanding side sd's labels; needs norm(w-1) and norm(9w-1) in the other arm's component.
  // complete side (exside): membership in the other side is decided exactly by an auxiliary connectivity test;
  // other side (partially explored): candidates only from its explored labels, membership in the complete side exact.
  int ex=exside; uint32_t n0=C0.s[0].n, n1=C0.s[1].n; (void)n0; (void)n1;
  int undecided=0;
  for(uint32_t i=0;i<nfk;i++){
    fkc q=fk[i]; lab Y1=norm(q.w-1,q.e,q.m), Y2=norm(9*q.w-1,q.e,q.m+2); if(overflow) return OVER;
    int o=1-q.sd; int i1=ls_find(&C0.s[o],Y1), i2=ls_find(&C0.s[o],Y2);
    if(o!=ex && r==0){ // other side incomplete: decide membership exactly by a connectivity test
      if(!i1) i1=member(Y1,o,L[o],&undecided);
      if(i1 && !i2) i2=member(Y2,o,L[o],&undecided);
    }
    if(i1 && i2){ meetY=Y1; meetH[0]=meetH[1]=q.sd; return FORK; }
  }
  return (r==0 && !undecided) ? OPENX : OPENCAP;
}
static void p128(char*buf, u128 x){ char t[64]; int n=0; if(!x){ strcpy(buf,"0"); return; } while(x){ t[n++]='0'+(int)(x%10); x/=10; } for(int i=0;i<n;i++) buf[i]=t[n-1-i]; buf[n]=0; }
int main(int argc,char**argv){
  double tcap = argc>1 ? atof(argv[1]) : 60;   // seconds per integer (all depths)
  cinit(&C0); cinit(&C1); for(int i=0;i<2;i++){ ls_init(&Cin[i],1<<10); ls_init(&Cout[i],1<<10); ls_init(&Cund[i],1<<10); } if(argc>2) AUXCAP=atol(argv[2]); if(argc>3) BIGX=atol(argv[3]); if(argc>4) CAP=atol(argv[4]); cfk=1<<14; fk=malloc(sizeof(fkc)*cfk);
  static const char*nm[]={"merged","paid","fork","open","opencap","overflow"};
  char row[32], tag[64]; unsigned long long A0,S0; char rs[64]; int D0,D1;
  printf("# tag\trow\tB\tdepth\tstatus\tn0\tn1\tx0\tx1\texhausted_side\tmeet_a\tmeet_m\thops0\thops1\tforkcands\tauxlabels\tnodes\tsec\n");
  while(scanf("%31s %llu %llu %63s %d %d %63s",row,&A0,&S0,rs,&D0,&D1,tag)==7){
    u128 R=0; for(char*p=rs;*p;p++) R=R*10+(*p-'0');
    int e00=0; { u64 t=S0; while(!(t&1)){ t>>=1; e00++; } }
    u128 B=(u128)A0+(u128)S0*R; char bb[64]; p128(bb,B);
    clock_t t0=clock(); DEADLINE=t0+(clock_t)(1.5*tcap*CLOCKS_PER_SEC);
    for(int d=D0; d<=D1; d++){
      u128 rr = (d>=127)?R:(R & (((u128)1<<d)-1)); u128 A=(u128)A0+(u128)S0*rr;
      setS((u128)S0<<d); clock_t t1=clock();
      int st=solve(A,e00+d); uint32_t mx0=xdone[0], mx1=xdone[1]; int mex=exside; double sec=(double)(clock()-t1)/CLOCKS_PER_SEC;
      char ma[64]="-"; int mm=-1; if(st>FORK){ meetH[0]=meetH[1]=-1; } if(st<=FORK){ p128(ma,meetY.a); mm=meetY.m; }
      printf("%s\t%s\t%s\t%d\t%s\t%u\t%u\t%u\t%u\t%d\t%s\t%d\t%d\t%d\t%u\t%ld\t%ld\t%.3f\n",tag,row,bb,d,nm[st],C0.s[0].n,C0.s[1].n,mx0,mx1,mex,ma,mm,meetH[0],meetH[1],nfk,auxlab,nodes,sec);
      fflush(stdout);
      if(st!=OPENX && st!=OPENCAP) break;
      if((double)(clock()-t0)/CLOCKS_PER_SEC>tcap){ printf("%s\t%s\t%s\t%d\ttimecap\n",tag,row,bb,d+1); break; }
    }
  }
  return 0;
}
