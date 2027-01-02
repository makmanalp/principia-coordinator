// Own code (Sonata), part m-830ec9150d52: cycles of the shortcut map of 3x+q (x -> x/2 or (3x+q)/2) and three tests on each.
// usage: cov QMAX NMAX  -> one line per cycle: q min N K a nontriv two W swap word   (exact 64/128-bit integers)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef __int128 i128;
static u64 gcd(u64 a, u64 b){ while(b){ u64 t=a%b; a=b; b=t;} return a; }
static u64 mulm(u64 a, u64 b, u64 m){ return (u64)((i128)a*b % m); }
static u64 powm(u64 b, u64 e, u64 m){ u64 r=1%m; b%=m; while(e){ if(e&1) r=mulm(r,b,m); b=mulm(b,b,m); e>>=1;} return r; }
static u64 inv3(u64 a){ // inverse of 3 modulo a (a coprime to 3)
  if(a==1) return 0; if(a%3==1) return (u64)(((i128)2*a+1)/3 % a); return (a+1)/3; }
static int N, K; static char w[128]; static u64 A;
static int lp, lq, st; static char fail[64]; static int seq[64], nseq;
static int parse(int pos){
  if(pos==N) return 1; if(fail[pos]) return 0;
  if(pos+lp<=N && !memcmp(w+pos,w,lp)){ seq[nseq++]=0; if(parse(pos+lp)) return 1; nseq--; }
  if(pos+lq<=N && !memcmp(w+pos,w+st,lq)){ seq[nseq++]=1; if(parse(pos+lq)) return 1; nseq--; }
  fail[pos]=1; return 0; }
static int c01(const char*s,int n){ int c=0; for(int i=0;i+1<n;i++) if(s[i]=='0'&&s[i+1]=='1') c++; return c; }
static int kcount(const char*s,int n){ int c=0; for(int i=0;i<n;i++) c+=(s[i]=='1'); return c; }
static int two_template(const char*cyc){   // some rotation, linear parse into P and Q, both present, at least 3 blocks, m+n > a/gcd(a,h,l)
  for(int r=0;r<N;r++){
    for(int i=0;i<N;i++) w[i]=cyc[(r+i)%N];
    for(lp=1;lp<N;lp++){
      int reps=0; while((reps+1)*lp<=N && !memcmp(w+reps*lp,w,lp)) reps++;
      int m=c01(w,lp), kp=kcount(w,lp);
      for(int c=1;c<=reps;c++){ st=c*lp;
        for(lq=1;lq<=N-st;lq++){
          if(lq==lp && !memcmp(w+st,w,lp)) continue;
          memset(fail,0,sizeof fail); nseq=0;
          if(!parse(0)) continue;
          int np=0,nq=0; for(int i=0;i<nseq;i++){ if(seq[i]) nq++; else np++; }
          if(!np||!nq||nseq<3) continue;
          int n=c01(w+st,lq), kq=kcount(w+st,lq);
          u64 d;
          if(A==1) d=1; else {
            u64 h=0,l=0; int nb=0, ka=K;
            for(int i=0;i<nseq;i++){ int kt=seq[i]?kq:kp, lt=seq[i]?lq:lp; ka-=kt;
              u64 term=mulm(powm(2,nb,A),powm(3,ka,A),A); if(seq[i]) l=(l+term)%A; else h=(h+term)%A; nb+=lt; }
            d=A/gcd(A,gcd(h,l)); }
          if((u64)(m+n)>d) return 1;
        } } } }
  return 0; }
static int w_blocks(const char*cyc){      // blocks W0 and W000 (n-a94a20ef85): two different boundary places that reach each other
  static int e1[64], e2[64], reach[64][64];
  for(int i=0;i<N;i++) for(int L=1;L+3<=N;L++){
    int any1=0; for(int j=0;j<L;j++) if(cyc[(i+j)%N]=='1'){ any1=1; break; }
    if(!any1) continue;
    for(int s=0;s<N;s++){ int ok=1; for(int j=0;j<L&&ok;j++) if(cyc[(s+j)%N]!=cyc[(i+j)%N]) ok=0;
      e1[s]=e2[s]=-1;
      if(ok && cyc[(s+L)%N]=='0'){ e1[s]=(s+L+1)%N; if(cyc[(s+L+1)%N]=='0'&&cyc[(s+L+2)%N]=='0') e2[s]=(s+L+3)%N; } }
    for(int s=0;s<N;s++) for(int t=0;t<N;t++) reach[s][t]=0;
    for(int s=0;s<N;s++){ if(e1[s]>=0) reach[s][e1[s]]=1; if(e2[s]>=0) reach[s][e2[s]]=1; }
    for(int k=0;k<N;k++) for(int s=0;s<N;s++) if(reach[s][k]) for(int t=0;t<N;t++) if(reach[k][t]) reach[s][t]=1;
    for(int s=0;s<N;s++) for(int t=s+1;t<N;t++) if(reach[s][t]&&reach[t][s]) return 1;
  }
  return 0; }
static int swap_sum(const char*cyc){      // a nonempty set of 01 occurrences inside the word read from the minimum with sum of 2^i/3^(ones before i) = 0 mod a
  static u64 u[64]; int r=0; u64 i3=inv3(A); int kb=0;
  for(int i=0;i+1<N;i++){ if(cyc[i]=='0'&&cyc[i+1]=='1') u[r++]= A==1?0:mulm(powm(2,i,A),powm(i3,kb,A),A); kb+=(cyc[i]=='1'); }
  if(r==0) return 0; if(A==1) return 1;
  if(r>26) return -1;
  int h1=r/2, h2=r-h1; u64 n1=1ULL<<h1, n2=1ULL<<h2;
  u64*s1=malloc(n1*sizeof(u64)); s1[0]=0;
  for(int b=0;b<h1;b++) for(u64 x=0;x<(1ULL<<b);x++) s1[x|(1ULL<<b)]=(s1[x]+u[b])%A;
  int cmp(const void*a,const void*b){ u64 x=*(u64*)a,y=*(u64*)b; return x<y?-1:x>y; }
  u64*sorted=malloc(n1*sizeof(u64)); memcpy(sorted,s1,n1*sizeof(u64)); qsort(sorted,n1,sizeof(u64),cmp);
  int zeros1=0; for(u64 x=0;x<n1;x++) if(s1[x]==0) zeros1++;
  int found=(zeros1>1);
  u64*s2=malloc(n2*sizeof(u64)); s2[0]=0;
  for(int b=0;b<h2&&!found;b++) for(u64 x=0;x<(1ULL<<b);x++){ u64 v=(s2[x]+u[h1+b])%A; s2[x|(1ULL<<b)]=v;
      u64 need=(A-v)%A; u64*p=bsearch(&need,sorted,n1,sizeof(u64),cmp); if(p){ found=1; } }
  free(s1); free(s2); free(sorted); return found; }
int main(int argc,char**argv){
  int QMAX=atoi(argv[1]), NMAX=atoi(argv[2]);
  for(int q=1;q<QMAX;q++){ if(q%2==0||q%3==0) continue;
    u64 lim=60ULL*q+200; static u64 extra[4096]; int nextra=0;
    for(u64 s=1;s<=lim;s++){
      u64 x=s; char cyc[64]; int n=0,k=0,ok=0;
      while(n<NMAX){ if(x&1){ cyc[n++]='1'; k++; x=(3*x+q)/2; } else { cyc[n++]='0'; x/=2; }
        if(x<s) break; if(x==s){ ok=1; break; } }
      if(!ok){
        // optional: cycles whose minimum is above the limit but which a start below the limit runs into without ever dropping below itself
        if(argc<4 || x<s) continue;
        u64 y=s; int dropped=0; for(int i=0;i<20000;i++){ y=(y&1)?(3*y+q)/2:y/2; if(y<s){ dropped=1; break; } if(y>(1ULL<<60)) { dropped=1; break; } }
        if(dropped) continue;
        u64 z=y, mn=y; int len=0; do{ z=(z&1)?(3*z+q)/2:z/2; len++; if(z<mn) mn=z; } while(z!=y && len<100000);
        if(z!=y || len>NMAX || mn<=lim) continue;
        int dup=0; for(int i=0;i<nextra;i++) if(extra[i]==mn) dup=1;
        if(dup) continue; extra[nextra++]=mn;
        x=mn; n=0; k=0; do{ if(x&1){ cyc[n++]='1'; k++; x=(3*x+q)/2; } else { cyc[n++]='0'; x/=2; } } while(x!=mn);
        s=s; N=n; K=k; cyc[n]=0;
        { u64 p3=1; for(int i=0;i<K;i++) p3*=3; u64 D=(1ULL<<N)-p3; A=D/gcd(D,(u64)q);
          int nontriv=((1ULL<<N) < (1ULL<<(2*K)));
          int f2=two_template(cyc), fw=w_blocks(cyc), fs=swap_sum(cyc);
          printf("%d %llu %d %d %llu %d %d %d %d %s\n",q,mn,N,K,A,nontriv,f2,fw,fs,cyc); }
        continue; }
      N=n; K=k; cyc[n]=0;
      u64 p3=1; for(int i=0;i<K;i++) p3*=3; u64 D=(1ULL<<N)-p3; A=D/gcd(D,(u64)q);
      int nontriv=((1ULL<<N) < (1ULL<<(2*K)));
      int f2=two_template(cyc), fw=w_blocks(cyc), fs=swap_sum(cyc);
      printf("%d %llu %d %d %llu %d %d %d %d %s\n",q,s,N,K,A,nontriv,f2,fw,fs,cyc);
    } }
  return 0; }
