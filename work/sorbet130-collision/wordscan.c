// Optimized scan: all primitive odd-states words e_0..e_{k-1} (cyclic classes) with S<3 (S = max-min of A_i - i*s/k),
// each is a genuine integer cycle of 3x+c for its reduced c = (2^s-3^k)/gcd(2^s-3^k, W)  (Bohm-Sontacchi; parity automatic).
// For each: lifts t, f in {1,2,4}, pair sums, coincidences / backward-propagation failures.
// usage: wordscan kmin kmax testall_kmax cmaxprint [sfac=3]  (scans s in [k, sfac*k]; rho<=sfac)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128; typedef unsigned __int128 u128; typedef long long ll;
static int k,s; static int e[64],A[64]; static i128 pow3[64];
static ll cnt_pat_S2,cnt_words,cnt_S2,cnt_S23,cnt_pat,cnt_coin,cnt_fail,cnt_c1; static ll cmaxprint;
static i128 W; static int testall; static int sfac=3;
static ll gcdll(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
static void pr128(i128 v){ if(v<0){putchar('-');v=-v;} char b[64];int n=0; if(v==0)b[n++]='0'; while(v){b[n++]='0'+(int)(v%10);v/=10;} while(n)putchar(b[--n]); }
static int cmp128(const void*a,const void*b){ i128 x=*(const i128*)a,y=*(const i128*)b; return x<y?-1:x>y; }
static ll gcdfloor(ll a,ll b);
static ll cdiv(ll a,ll b){ return -((-a)>=0? (-a)/b : -(( a)/ -b )); } // placeholder not used
static ll ceilq(ll a, ll b){ /* ceil(a/b), b>0 */ ll q=a/b; if(a%b && a>0) q++; return q; }
static ll ceilneg(ll a,ll b){ // ceil for any sign a, b>0
  ll q = a / b; if (a % b != 0 && a > 0) q++; return q; }
static void leaf(void){
  // canonical rotation / primitive
  int zeros[64],nz=0; for(int i=0;i<k;i++){ if((ll)k*A[i]-(ll)i*s==0) zeros[nz++]=i; }
  for(int z=1;z<nz;z++){ int i=zeros[z]; for(int j=0;j<k;j++){ int a=e[j],b=e[(i+j)%k]; if(a!=b){ if(b<a) return; break; } } }
  for(int r=1;r<k;r++) if(k%r==0){ int ok=1; for(int j=0;j<k;j++) if(e[j]!=e[(j+r)%k]){ok=0;break;} if(ok) return; }
  cnt_words++;
  // S numerator (units 1/k)
  ll Sn=0; for(int i=0;i<k;i++){ ll B=(ll)k*A[i]-(ll)i*s; if(B>Sn)Sn=B; }
  int S2 = (Sn < 2LL*k);
  if(S2) cnt_S2++; else cnt_S23++;
  i128 D=((i128)1<<s)-pow3[k]; int neg=D<0; u128 aD=neg?-D:D;
  u128 r=(u128)W%aD; ll g=gcdll((ll)aD,(ll)r); // aD < 2^63
  i128 c=D/g; i128 x0=W/g;
  if(c==1||c==-1) cnt_c1++;
  // orbit
  i128 xs[64]; xs[0]=x0; for(int i=0;i+1<k;i++){ i128 y=3*xs[i]+c; if(y % ((i128)1<<e[i])!=0){fprintf(stderr,"parity!\n");exit(1);} xs[i+1]=y>>e[i]; if((xs[i+1]&1)==0){fprintf(stderr,"even!\n");exit(1);} }
  { i128 y=3*xs[k-1]+c; if((y>>e[k-1])!=x0||(y&1)){ fprintf(stderr,"not closing\n");exit(1);} }
  int gg=0; { ll a=k,b=s; while(b){ll t=a%b;a=b;b=t;} gg=(int)a; }
  int p=s/gg,q=k/gg;
  int doTest = testall || !S2;
  int N=0,ts[64];
  for(int t=0;t<q;t++){ if((ll)Sn*q+(ll)t*k < 3LL*q*k) ts[N++]=t; }
  int pat=0,coin=0,fail=0; int fmax=1;
  static int fexp[64][64]; static i128 y[64][64];
  if(doTest){
    for(int ti=0;ti<N;ti++){ int t=ts[ti]; int j=0; while(((ll)j*p-t)%q!=0) j++;
      for(int i=0;i<k;i++){ int ii=i+j; ll Ai=A[ii%k]+(ll)(ii/k)*s; ll cl=ceilq((ll)ii*p,q); ll h=Ai-cl; ll cli=ceilq((ll)i*p,q); ll un=cli*q-(ll)i*p; int ex=(int)(h+(un<t?1:0)); if(ex<0||ex>2){fprintf(stderr,"ex %d\n",ex);exit(1);} fexp[ti][i]=ex; if(ex==2)fmax=4; else if(ex==1&&fmax<2)fmax=2; y[ti][i]=((i128)1<<ex)*xs[ii%k]; }
    }
    // check eq(1)
    for(int ti=0;ti<N;ti++)for(int i=0;i<k;i++){ ll ci=1LL<<(ceilq((ll)(i+1)*p,q)-ceilq((ll)i*p,q)); i128 L=(i128)ci*y[ti][(i+1)%k], R=3*y[ti][i]+c*((i128)1<<fexp[ti][i]); if(L!=R){fprintf(stderr,"eq1 fails\n");exit(1);} }
    int P=N*(N+1)/2; static i128 sums[2200]; static int pa[2200],pb[2200];
    int n=0; for(int a=0;a<N;a++)for(int b=a;b<N;b++){pa[n]=a;pb[n]=b;n++;}
    // pattern 1+1 vs 1+4 at date i: exists pair with (f,f')=(1,1) and pair with {1,4}
    for(int i=0;i<k;i++){ int h11=0,h14=0; for(int a=0;a<N;a++){ if(fexp[a][i]==0){ for(int b=a;b<N;b++){ } } }
      for(int n2=0;n2<P;n2++){ int fa=fexp[pa[n2]][i],fb=fexp[pb[n2]][i]; if(fa==0&&fb==0)h11=1; if((fa==0&&fb==2)||(fa==2&&fb==0))h14=1; }
      if(h11&&h14) pat++; }
    if(pat){ if(S2) cnt_pat_S2++; else cnt_pat++; }
    if(fmax==4 || !S2 || testall){
      for(int i=0;i<k;i++){
        static i128 srt[2200]; // sort sums with tags: pack (sum) then find dups by checking sorted copy then linear scan of originals
        for(int n2=0;n2<P;n2++){ sums[n2]=y[pa[n2]][i]+y[pb[n2]][i]; srt[n2]=sums[n2]; }
        qsort(srt,P,sizeof(i128),cmp128);
        int dup=0; for(int n2=1;n2<P;n2++) if(srt[n2]==srt[n2-1]) {dup=1;break;}
        if(dup){ // enumerate dup pairs
          for(int a=0;a<P;a++)for(int b=a+1;b<P;b++) if(sums[a]==sums[b]){ coin++; int i0=(i+k-1)%k;
            i128 J0=y[pa[a]][i0]+y[pb[a]][i0]-y[pa[b]][i0]-y[pb[b]][i0];
            if(J0!=0){ fail++;
              printf("FAIL c="); pr128(c); printf(" k=%d s=%d S=%lld/%d date=%d pairs=(%d,%d)(%d,%d) fprev=(%d,%d | %d,%d) Jprev=",k,s,Sn,k,i,ts[pa[a]],ts[pb[a]],ts[pa[b]],ts[pb[b]],1<<fexp[pa[a]][i0],1<<fexp[pb[a]][i0],1<<fexp[pa[b]][i0],1<<fexp[pb[b]][i0]); pr128(J0); printf(" x0="); pr128(x0); printf("\n"); }
            else { printf("COINC(both dates) c="); pr128(c); printf(" k=%d s=%d S=%lld/%d date=%d pairs=(%d,%d)(%d,%d) x0=",k,s,Sn,k,i,ts[pa[a]],ts[pb[a]],ts[pa[b]],ts[pb[b]]); pr128(x0); printf("\n"); }
          }
        }
      }
    }
    if(coin) cnt_coin++; if(fail) cnt_fail++;
  }
  ll ac = (ll)(c<0?-c:c);
  if(ac<=cmaxprint && (c>0)){
    printf("CYC c="); pr128(c); printf(" k=%d s=%d rho=%d/%d S=%lld/%d N=%d fmax=%d pat=%d coin=%d fail=%d e=",k,s,p,q,Sn,k,N,fmax,pat,coin,fail);
    for(int i=0;i<k;i++)printf("%d",e[i]); printf(" orbit="); for(int i=0;i<k;i++){pr128(xs[i]);putchar(i+1<k?',':' ');} printf("\n");
  }
  if(c<0 && ac<=cmaxprint){
    printf("CYCNEG c="); pr128(c); printf(" k=%d s=%d rho=%d/%d S=%lld/%d N=%d fmax=%d pat=%d coin=%d fail=%d e=",k,s,p,q,Sn,k,N,fmax,pat,coin,fail);
    for(int i=0;i<k;i++)printf("%d",e[i]); printf(" orbit="); for(int i=0;i<k;i++){pr128(xs[i]);putchar(i+1<k?',':' ');} printf("\n");
  }
}
static void rec(int i){
  if(i==k){ if(A[k]==s) leaf(); return; }
  int rem=k-i;
  for(int ei=1; A[i]+ei+(rem-1)<=s; ei++){
    int A2=A[i]+ei;
    if(i+1<k){ ll B=(ll)k*A2-(ll)(i+1)*s; if(B<0) continue; if(B>=3LL*k) break; }
    else if(A2!=s) continue;
    e[i]=ei; A[i+1]=A2;
    i128 Wsave=W; W+=pow3[k-1-(i+1)]* ((i128)1<<0); // placeholder replaced below
    W=Wsave;
    rec(i+1);
  }
}
// W needs 2^{A_j}: handle via recomputation at leaf for simplicity -> override leaf's W
static void rec2(int i,i128 Wc){
  if(i==k){ if(A[k]==s){ W=Wc; leaf(); } return; }
  int rem=k-i;
  for(int ei=1; A[i]+ei+(rem-1)<=s; ei++){
    int A2=A[i]+ei;
    if(i+1<k){ ll B=(ll)k*A2-(ll)(i+1)*s; if(B<0) continue; if(B>=3LL*k) break; }
    else if(A2!=s) continue;
    e[i]=ei; A[i+1]=A2;
    i128 Wn=Wc; if(i+1<k) Wn+=pow3[k-1-(i+1)]*((i128)1<<A2);
    rec2(i+1,Wn);
  }
}
int main(int argc,char**argv){
  int kmin=atoi(argv[1]),kmax=atoi(argv[2]); int tk=atoi(argv[3]); cmaxprint=atoll(argv[4]); if(argc>5) sfac=atoi(argv[5]);
  pow3[0]=1; for(int i=1;i<64;i++)pow3[i]=pow3[i-1]*3;
  for(k=kmin;k<=kmax;k++){
    cnt_pat_S2=cnt_words=cnt_S2=cnt_S23=cnt_pat=cnt_coin=cnt_fail=cnt_c1=0; testall=(k<=tk);
    for(s=k;s<=sfac*k;s++){ A[0]=0; rec2(0, pow3[k-1]); }
    printf("SUMMARY k=%d words=%lld S<2=%lld S2to3=%lld |c|=1:%lld pattern1114(S>=2)=%lld pattern1114(S<2,extended lifts)=%lld coincidence=%lld failures=%lld testall=%d\n",k,cnt_words,cnt_S2,cnt_S23,cnt_c1,cnt_pat,cnt_pat_S2,cnt_coin,cnt_fail,testall);
    fflush(stdout);
  }
}
