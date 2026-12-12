/* Own code (Dingus24 audit): dyadic coalescence cover for n-701f926494, 256-bit exact arithmetic.
   Vertex = affine form x + 3^k * R'. Split R' = bit + 2R'', take the forced shortcut step, merge equal images. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>
typedef struct { uint64_t w[4]; } Z;
typedef struct { Z x; int k, c; } V;
static Z zadd(Z a, Z b){ Z r; unsigned __int128 cy=0; for(int i=0;i<4;i++){ cy+=(unsigned __int128)a.w[i]+b.w[i]; r.w[i]=(uint64_t)cy; cy>>=64; } if(cy){fprintf(stderr,"overflow\n");exit(2);} return r; }
static Z zhalf(Z a){ Z r; for(int i=0;i<4;i++) r.w[i]=(a.w[i]>>1)|(i<3?(a.w[i+1]<<63):0); return r; }
static int zeq(const Z*a,const Z*b){ return a->w[0]==b->w[0]&&a->w[1]==b->w[1]&&a->w[2]==b->w[2]&&a->w[3]==b->w[3]; }
#define MAXK 160
static Z pow3[MAXK+1];
static int LIMIT; static V *level[64]; static int cnt[64];
static int *par; static int ncomp;
static int *tab; static unsigned *stamp; static unsigned gen; static int mask;
static unsigned long long leaves, missing, visits, hist[64], mod8[8];
static FILE *out;
static int find(int x){ while(par[x]!=x){ par[x]=par[par[x]]; x=par[x]; } return x; }
static void visit(int d, uint64_t res, int lo, int hi){
  visits++;
  if(lo==hi){ leaves++; hist[d]++; if(d>=3) mod8[res&7]++; if(out) fprintf(out,"%llu %d\n",(unsigned long long)res,d); return; }
  if(d==LIMIT){ missing++; fprintf(stderr,"MISSING %llu depth %d\n",(unsigned long long)res,d); return; }
  V *old=level[d], *nxt=level[d+1]; int n=cnt[d];
  for(int bit=0;bit<2;bit++){
    int m=0; gen++; for(int i=0;i<ncomp;i++) par[i]=i;
    for(int i=0;i<n;i++){
      Z y=old[i].x; int k=old[i].k;
      if(bit) y=zadd(y,pow3[k]);
      if(y.w[0]&1){ Z t=zadd(zadd(y,y),y); Z one={{1,0,0,0}}; y=zadd(t,one); k++; assert(k<MAXK); }
      y=zhalf(y);
      uint64_t h=y.w[0]*0x9e3779b97f4a7c15ULL ^ y.w[1]*0xc2b2ae3d27d4eb4fULL ^ y.w[2]*0x165667b19e3779f9ULL ^ y.w[3]*0x27d4eb2f165667c5ULL ^ (uint64_t)k*0x8cb92ba72f3d8dd7ULL;
      unsigned s=(unsigned)((h^(h>>29))&mask);
      for(;;s=(s+1)&mask){
        if(stamp[s]!=gen){ stamp[s]=gen; tab[s]=m; nxt[m].x=y; nxt[m].k=k; nxt[m].c=old[i].c; m++; break; }
        V *b=&nxt[tab[s]];
        if(b->k==k && zeq(&b->x,&y)){ int u=find(old[i].c), v=find(b->c); if(u!=v) par[u]=v; break; }
      }
    }
    int l=find(lo), r=find(hi);
    if(l!=r) for(int i=0;i<m;i++) nxt[i].c=find(nxt[i].c);
    cnt[d+1]=m;
    visit(d+1,res+((uint64_t)bit<<d),l,r);
  }
}
int main(int argc,char**argv){
  assert(argc>=3); LIMIT=atoi(argv[2]); assert(LIMIT>=0&&LIMIT<62);
  FILE*f=fopen(argv[1],"r"); assert(f); out=argc>3?fopen(argv[3],"w"):NULL;
  memset(pow3,0,sizeof pow3); pow3[0].w[0]=1; for(int i=1;i<=MAXK;i++) pow3[i]=zadd(zadd(pow3[i-1],pow3[i-1]),pow3[i-1]);
  int n,lo,hi; assert(fscanf(f,"%d %d %d %d",&n,&ncomp,&lo,&hi)==4);
  for(int i=0;i<=LIMIT;i++){ level[i]=malloc(sizeof(V)*(size_t)n); assert(level[i]); }
  par=malloc(sizeof(int)*(size_t)ncomp); int sz=16; while(sz<4*n) sz*=2; mask=sz-1; tab=malloc(sizeof(int)*(size_t)sz); stamp=calloc((size_t)sz,sizeof(unsigned));
  for(int i=0;i<n;i++){ char s[200]; int k,c; assert(fscanf(f,"%199s %d %d",s,&k,&c)==3); assert(k>=0&&k+LIMIT<MAXK&&c>=0&&c<ncomp);
    Z a; memset(&a,0,sizeof a); size_t L=strlen(s); assert(L<=64);
    for(size_t j=0;j<L;j++){ char ch=s[L-1-j]; int v=ch>='0'&&ch<='9'?ch-'0':ch-'a'+10; assert(v>=0&&v<16); a.w[j/16]|=(uint64_t)v<<(4*(j%16)); }
    level[0][i].x=a; level[0][i].k=k; level[0][i].c=c; }
  cnt[0]=n; visit(0,0,lo,hi);
  printf("leaves %llu missing %llu visits %llu\nhist",leaves,missing,visits);
  for(int i=0;i<=LIMIT;i++) if(hist[i]) printf(" %d:%llu",i,hist[i]);
  printf("\nmod8"); for(int i=0;i<8;i++) printf(" %llu",mod8[i]); printf("\n"); return 0;
}
