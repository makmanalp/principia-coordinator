// Sorbet115: anton matching target (n-872042f921). Fast version.
// usage: ./fast q lgX family [params...]
//  families: plain | drop num den | res kind m [num den] | filt rho_num rho_den | hk <mode> <lam_num> <lam_den>
//  R_q(y)=(3y+q*2^v2(y))/4 (n-07f06e2caa; same as work/anton-mod16/ref.py). F_q(u)=1 iff orbit reaches a power of 2 before a half-integer.
//  Orbits that neither hit a power of two nor a half-integer in 4000 steps (cycles of the q-world, escape) count as F=0.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned long long u64; typedef long long i64; typedef uint32_t u32;
typedef struct { u32 x,y; u64 p; } Node;
static int Q; static u64 N;
static int Fq(u64 u){ u64 y=u; for(int s=0;s<4000;s++){ int v=__builtin_ctzll(y); if((y>>v)==1) return 1; i64 z=3*(i64)y+(i64)Q*(1LL<<v); if(z&3) return 0; y=z/4; if(y>(1ULL<<58)) return 0;} return 2; }
static int cmpN(const void*a,const void*b){ u64 x=((Node*)a)->p,y=((Node*)b)->p; if(x!=y) return x<y?-1:1; const Node*A=a,*B=b; if(A->x!=B->x) return A->x<B->x?-1:1; return A->y<B->y?-1:(A->y>B->y);}
static Node *Bn,*Dn; static i64 nB,nD;
static char *Fv; static i64 ncap=0;
static void build(void){
  Fv=calloc(N/2+2,1); i64 nsurv=0; for(u64 u=1;u<=N;u+=2){ int f=Fq(u); if(f==2) ncap++; if(f==1){Fv[u/2]=1;nsurv++;} }
  u32 *S=malloc(sizeof(u32)*nsurv); i64 k=0; for(u64 u=1;u<=N;u+=2) if(Fv[u/2]) S[k++]=u;
  nD=0; for(i64 i=0;i<nsurv;i++){ for(i64 j=0;j<nsurv && (u64)S[i]*S[j]<=N;j++) nD++; }
  Dn=malloc(sizeof(Node)*nD); k=0;
  for(i64 i=0;i<nsurv;i++) for(i64 j=0;j<nsurv && (u64)S[i]*S[j]<=N;j++){ Dn[k].x=S[i]; Dn[k].y=S[j]; Dn[k].p=(u64)S[i]*S[j]; k++; }
  nB=0; for(u64 a=1;a*a<=N*4/3+10;a+=2) for(u64 b=(3*a+3)/4|1;4*b<=4*a*4/3+0 && 1;b+=2){ if(!(3*a<=4*b&&3*b<=4*a)) { if(3*b>4*a) break; else continue;} if(a*b<=N) nB++; }
  Bn=malloc(sizeof(Node)*nB); k=0;
  for(u64 a=1;a*a<=N*4/3+10;a+=2) for(u64 b=(3*a+3)/4|1;;b+=2){ if(3*b>4*a) break; if(!(3*a<=4*b)) continue; if(a*b<=N){Bn[k].x=a;Bn[k].y=b;Bn[k].p=a*b;k++;} }
  nB=k; qsort(Bn,nB,sizeof(Node),cmpN); qsort(Dn,nD,sizeof(Node),cmpN); free(S);
}
// class key functions
static int KIND,M;
static u64 key(u32 x,u32 y){ switch(KIND){ case 0: return (u64)(x%M)*M+(y%M); case 1: return x%M; case 3:{u64 a=x%M,b=y%M; return a<b?a*M+b:b*M+a;} case 4: return (u64)((x*(u64)y)%M); case 5: {u64 a=x%M,b=y%M; return a<b?a:b;} default: return 0;} }
// greedy exact for nested/monotone-interval neighbourhoods: B ascending, D ascending; D allowed iff p/K <= pd <= p. lo via num/den: pd*num >= p*den (num=0: no lower bound)
typedef struct { i64 matched,rejected; u64 firstfail; } GR;
static GR greedy_group(Node**Bl,i64 nb,Node**Dl,i64 nd,u64 num,u64 den){
  GR g={0,0,0}; i64 ptr=0, avail=0; // ptr: next unused D index (monotone assignment)
  i64 lo=0;
  for(i64 i=0;i<nb;i++){ u64 p=Bl[i]->p;
    if(num){ while(lo<nd && Dl[lo]->p*den < p*num) lo++; } else lo=0;
    if(ptr<lo) ptr=lo;
    if(ptr<nd && Dl[ptr]->p<=p){ g.matched++; ptr++; } else { g.rejected++; if(!g.firstfail||p<g.firstfail) g.firstfail=p; }
  } (void)avail; return g; }
static int cmpkeyp(const void*a,const void*b){ const Node*A=*(Node**)a,*B=*(Node**)b; u64 ka=key(A->x,A->y),kb=key(B->x,B->y); if(ka!=kb) return ka<kb?-1:1; if(A->p!=B->p) return A->p<B->p?-1:1; return 0; }
static void do_greedy(u64 num,u64 den,int usekey,const char*name,Node*Dsel,i64 nDsel){
  Node **bp=malloc(sizeof(Node*)*nB),**dp=malloc(sizeof(Node*)*(nDsel+1));
  for(i64 i=0;i<nB;i++) bp[i]=&Bn[i]; for(i64 i=0;i<nDsel;i++) dp[i]=&Dsel[i];
  GR tot={0,0,0};
  if(!usekey){ tot=greedy_group(bp,nB,dp,nDsel,num,den); }
  else{ qsort(bp,nB,sizeof(Node*),cmpkeyp); qsort(dp,nDsel,sizeof(Node*),cmpkeyp);
    i64 bi=0,di=0; while(bi<nB){ u64 k=key(bp[bi]->x,bp[bi]->y); i64 bj=bi; while(bj<nB&&key(bp[bj]->x,bp[bj]->y)==k) bj++;
      while(di<nDsel && key(dp[di]->x,dp[di]->y)<k) di++; i64 dj=di; while(dj<nDsel&&key(dp[dj]->x,dp[dj]->y)==k) dj++;
      GR g=greedy_group(bp+bi,bj-bi,dp+di,dj-di,num,den); if(getenv("KEYDBG")) printf("   class %llu: nB=%lld nD=%lld rejected=%lld firstfail=%llu\n",k,(long long)(bj-bi),(long long)(dj-di),(long long)g.rejected,g.firstfail); tot.matched+=g.matched; tot.rejected+=g.rejected; if(g.firstfail&&(!tot.firstfail||g.firstfail<tot.firstfail)) tot.firstfail=g.firstfail; bi=bj; } }
  printf("q=%d X=%llu %s nB=%lld nD=%lld matched=%lld deficit=%lld def/X=%.5f def/B=%.4f firstfail=%llu\n",Q,N,name,(long long)nB,(long long)nDsel,(long long)tot.matched,(long long)tot.rejected,(double)tot.rejected/N,(double)tot.rejected/nB,tot.firstfail);
  free(bp);free(dp);
}
// ---- Hopcroft-Karp on explicit edges ----
static int32_t *adj; static i64 *off,*mB,*mD,*dist,*qu,*itp;
static int bfs(i64 nb,i64 nd){ i64 h=0,t=0; int found=0; for(i64 i=0;i<nb;i++){ if(mB[i]<0){dist[i]=0;qu[t++]=i;} else dist[i]=-1; }
  while(h<t){ i64 u=qu[h++]; for(i64 e=off[u];e<off[u+1];e++){ i64 v=adj[e]; i64 w=mD[v]; if(w<0) found=1; else if(dist[w]<0){dist[w]=dist[u]+1;qu[t++]=w;} } } return found; }
static int dfs(i64 u){ // iterative-recursive; depth bounded by path length (small)
  for(;itp[u]<off[u+1];itp[u]++){ i64 v=adj[itp[u]]; i64 w=mD[v]; if(w<0 || (dist[w]==dist[u]+1 && dfs(w))){ mB[u]=v; mD[v]=u; itp[u]++; return 1; } } dist[u]=-1; return 0; }
static i64 hk(i64 nb,i64 nd){ for(i64 i=0;i<nb;i++) mB[i]=-1; for(i64 i=0;i<nd;i++) mD[i]=-1; i64 m=0;
  while(bfs(nb,nd)){ for(i64 i=0;i<nb;i++) itp[i]=off[i]; for(i64 i=0;i<nb;i++) if(mB[i]<0 && dfs(i)) m++; } return m; }
static int hkpred(int mode,double lam,const Node*b,const Node*d){
  double a=b->x,bb=b->y,c=d->x,dd=d->y;
  switch(mode){ case 0: return c<=lam*a && dd<=lam*bb;                    // dom: each factor grows at most lam (lam=1: both factors nonincreasing)
   case 1: return c<=lam*a && c>=a/lam && dd<=lam*bb && dd>=bb/lam;       // mult: each factor within ratio lam
   case 2: return (d->x==b->x)||(d->y==b->y);                              // keep one factor in place
   case 3: return (d->x==b->x)||(d->y==b->y)||(d->x==b->y)||(d->y==b->x); // keep one factor, either position
   case 4: return (c<=lam*a && dd<=lam*bb) || (c<=lam*bb && dd<=lam*a);   // dom up to swap
   case 5: { double mx=a>bb?a:bb, mo=c>dd?c:dd; return mo<=lam*mx; }      // max output factor <= lam * max input factor
  } return 0; }
static void do_hk(int mode,double lam,const char*name){
  // build CSR over B (sorted by product); D candidates: product<=p
  i64 cap=0; off=malloc(sizeof(i64)*(nB+1)); i64 ecap=1<<20; adj=malloc(sizeof(int32_t)*ecap); i64 ne=0; i64 dlim=0;
  for(i64 i=0;i<nB;i++){ off[i]=ne; while(dlim<nD && Dn[dlim].p<=Bn[i].p) dlim++;
    for(i64 j=0;j<dlim;j++) if(hkpred(mode,lam,&Bn[i],&Dn[j])){ if(ne==ecap){ ecap*=2; if(ecap>300000000LL){printf("edge cap exceeded\n");return;} adj=realloc(adj,sizeof(int32_t)*ecap);} adj[ne++]=j; } }
  off[nB]=ne; (void)cap;
  mB=malloc(sizeof(i64)*nB); mD=malloc(sizeof(i64)*nD); dist=malloc(sizeof(i64)*nB); qu=malloc(sizeof(i64)*nB); itp=malloc(sizeof(i64)*nB);
  i64 m=hk(nB,nD);
  // first failing product: binary search over group boundaries
  u64 ff=0; if(m<nB){ i64 lo=0,hi=nB; // largest prefix size with full matching, restricted to group boundaries
    while(lo<hi){ i64 mid=(lo+hi+1)/2; while(mid<nB && mid>0 && Bn[mid].p==Bn[mid-1].p) mid++; if(mid>hi) mid=hi; if(hk(mid,nD)==mid) lo=mid; else hi=mid-1; if(lo>=hi) break; }
    // lo = largest full prefix (approx at group boundary); failing product = product of node lo
    i64 f=lo; while(f<nB && hk(f+1,nD)==f+1) f++; ff=Bn[f<nB?f:nB-1].p; }
  printf("q=%d X=%llu %s nB=%lld nD=%lld edges=%lld matched=%lld deficit=%lld def/X=%.5f def/B=%.4f firstfail=%llu\n",Q,N,name,(long long)nB,(long long)nD,(long long)ne,(long long)m,(long long)(nB-m),(double)(nB-m)/N,(double)(nB-m)/nB,ff);
}
static void do_plain(void){
  // exact test D(P)>=B(P) for every P<=X; report first failure, min difference, ratio at powers of two
  i64 i=0,j=0; i64 minD=1LL<<60; u64 minP=0; u64 ffail=0; u64 nextpow=1ULL<<8; double minratio=1e9; u64 minrP=0;
  while(i<nB||j<nD){ u64 p; if(i<nB&&(j>=nD||Bn[i].p<=Dn[j].p)) p=Bn[i].p; else p=Dn[j].p; while(i<nB&&Bn[i].p==p) i++; while(j<nD&&Dn[j].p==p) j++;
    i64 d=j-i; if(d<minD){minD=d;minP=p;} if(d<0&&!ffail) ffail=p; if(p>=64){ double r=(double)j/(double)(i>0?i:1); if(i>0&&r<minratio){minratio=r;minrP=p;} }
    while(p>=nextpow){ /* print at pow2 boundary, after processing p>=nextpow: approximate with counts up to p */ nextpow<<=1; }
  }
  printf("q=%d X=%llu plain: B=%lld D=%lld D-B=%lld  first P with D<B: %llu  min(D-B)=%lld at P=%llu  min D/B (P>=64)=%.4f at P=%llu  ncap(orbits unresolved)=%lld\n",Q,N,(long long)nB,(long long)nD,(long long)(nD-nB),ffail,(long long)minD,minP,minratio,minrP,(long long)ncap);
  for(int lg=8;(1ULL<<lg)<=N;lg+=2){ u64 P=1ULL<<lg; i64 cb=0,cd=0; while(cb<nB&&Bn[cb].p<=P) cb++; while(cd<nD&&Dn[cd].p<=P) cd++; printf("   2^%d: B=%lld D=%lld D/B=%.4f D-B=%lld\n",lg,(long long)cb,(long long)cd,(double)cd/cb,(long long)(cd-cb)); }
}
int main(int argc,char**argv){
  Q=atoi(argv[1]); int lg=atoi(argv[2]); N=1ULL<<lg; const char*fam=argv[3]; build();
  char name[200];
  if(getenv("THIN")){ double th=atof(getenv("THIN")); u64 seed=getenv("SEED")?atoll(getenv("SEED")):1; i64 k=0; for(i64 i=0;i<nD;i++){ u64 h=(Dn[i].x*0x9E3779B97F4A7C15ULL)^(Dn[i].y*0xC2B2AE3D27D4EB4FULL)^(seed*0x165667B19E3779F9ULL); h^=h>>31; h*=0xD6E8FEB86659FD93ULL; h^=h>>29; if((h>>11)*(1.0/9007199254740992.0)<th) Dn[k++]=Dn[i]; } nD=k; }
  if(!strcmp(fam,"plain")) do_plain();
  else if(!strcmp(fam,"drop")){ u64 num=atoll(argv[4]),den=atoll(argv[5]); snprintf(name,200,"drop cd>=ab*%llu/%llu",num,den); do_greedy(num,den,0,name,Dn,nD); }
  else if(!strcmp(fam,"res")){ KIND=atoi(argv[4]); M=atoi(argv[5]); u64 num=argc>6?atoll(argv[6]):0,den=argc>7?atoll(argv[7]):1; snprintf(name,200,"res kind=%d m=%d%s",KIND,M,num?" +drop":""); do_greedy(num,den,1,name,Dn,nD); }
  else if(!strcmp(fam,"filt")){ // output comparable within ratio rho (num/den)
    double rho=(double)atoll(argv[4])/atoll(argv[5]); Node*Ds=malloc(sizeof(Node)*nD); i64 k=0; for(i64 i=0;i<nD;i++){ double r=(double)Dn[i].x/Dn[i].y; if(r<=rho&&r>=1/rho) Ds[k++]=Dn[i]; }
    snprintf(name,200,"outputs ratio in [1/%.3f,%.3f]",rho,rho); do_greedy(0,1,0,name,Ds,k); }
  else if(!strcmp(fam,"cap")){ // both output factors <= M (M=argv[4])
    u64 Mx=atoll(argv[4]); Node*Ds=malloc(sizeof(Node)*nD); i64 k=0; for(i64 i=0;i<nD;i++) if(Dn[i].x<=Mx&&Dn[i].y<=Mx) Ds[k++]=Dn[i];
    snprintf(name,200,"outputs both factors <= %llu",Mx); do_greedy(0,1,0,name,Ds,k); }
  else if(!strcmp(fam,"hk")){ int mode=atoi(argv[4]); double lam=atof(argv[5]); snprintf(name,200,"hk mode=%d lam=%.3f",mode,lam); do_hk(mode,lam,name); }
  return 0; }
