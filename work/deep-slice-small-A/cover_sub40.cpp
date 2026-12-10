// Certificate search: every z not divisible by 3 has a T-predecessor m = 67 mod 972
// (T = shortcut map) with 27K*v > 4m+2 on every node v of the path m -> z and 9K(2z-1) > 4m+2.
// Classes z = r + 3^j t (t>=0). Backward moves: D v->2v ; I v->(2v-1)/3 (needs v = 2 mod 3 uniformly).
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef __int128 I;
typedef unsigned long long U;
static const I K=196609;
static I p3[70];
static int J; static I R;            // current class r mod 3^J
static long long nodes, cap;
struct Node{I al; int a,b;};
static Node path[200]; static int plen;
static int MODE_E;                   // extra: require m = -1 mod 2^E0 (E0>=2)
static I TM, TR;                     // target modulus 2^(E0)*243 ... residue
static bool found; static Node hitpath[200]; static int hitlen;
static inline I beta(const Node&n){ return (((I)1)<<n.a)*p3[J-n.b]; }
// rho_x < c * rho_y  with rho = 2^a/3^b, c = num/den
static inline bool rho_lt(int a1,int b1,int a2,int b2,I num,I den){
  int sa=a1<a2?a1:a2, sb=b1<b2?b1:b2; a1-=sa;a2-=sa;b1-=sb;b2-=sb;   // cancel common factors (no overflow)
  if(a1>80||a2>80||b1>45||b2>45){fprintf(stderr,"rho range\n");exit(2);}
  return den*(((I)1)<<a1)*p3[b2] < num*(((I)1)<<a2)*p3[b1]; }
static void dfs(I al,int a,int b,int amin,int bmin){
  if(found||nodes>=cap) return; nodes++;
  if(plen>=190){fprintf(stderr,"path too long\n");exit(2);}
  path[plen++]={al,a,b};
  // hit?
  if(a>=MODE_E+1 && J-b>=5 && al%TM==TR){
    // endpoint: rho < 9K/2 ; path: rho < (27K/4)*rho_min
    if(rho_lt(a,b,0,0,9*K,2) && rho_lt(a,b,amin,bmin,27*K,4)){
      found=true; hitlen=plen; for(int i=0;i<plen;i++)hitpath[i]=path[i]; plen--; return; }
  }
  if(al%3!=0){
    // I move
    if(J-b>=6 && al%3==2){
      int na=a+1, nb=b+1; int am=amin,bm=bmin;
      if(rho_lt(na,nb,am,bm,1,1)){am=na;bm=nb;}
      dfs((2*al-1)/3,na,nb,am,bm);
    }
    // D move (keep rho < 9K/2)
    if(rho_lt(a+1,b,0,0,9*K,2)) dfs(2*al,a+1,b,amin,bmin);
  }
  plen--;
}
static bool reaches1(I z){ for(long s=0;s<100000;s++){ if(z==1) return true; z=(z&1)?(3*z+1)/2:z/2; } return false; }
static long long ncert, nsmall, nfail, maxt0g; static long long bydepth[70]; static int maxlen; static U hsh=1469598103934665603ULL;
static FILE* out;
static char* s128(I x){ static char buf[8][50]; static int k; char*b=buf[k++&7]; char t[50]; int n=0; if(x==0)t[n++]='0'; while(x>0){t[n++]='0'+(int)(x%10);x/=10;} for(int i=0;i<n;i++)b[i]=t[n-1-i]; b[n]=0; return b; }
static void solve(I r,int j,int jmax){
  J=j; R=r; nodes=0; plen=0; found=false;
  dfs(r,0,0,0,0);
  if(found){
    Node m=hitpath[hitlen-1]; I q=beta(m), p=m.al;
    long long t0=0;
    for(int i=0;i<hitlen;i++){
      I bi=beta(hitpath[i]), ai=hitpath[i].al;
      I lhs=27*K*bi-4*q, rhs=4*p+2-27*K*ai;       // need t*lhs > rhs
      if(i==0){ lhs=18*K*bi-4*q; rhs=4*p+2-9*K*(2*ai-1); }
      if(lhs<=0){ fprintf(stderr,"slope fail\n"); exit(1);}
      if(rhs>=0){ long long t=(long long)(rhs/lhs)+1; if(t>t0)t0=t; }
    }
    for(long long t=0;t<t0;t++){ nsmall++; if(!reaches1(r+p3[j]*t)){fprintf(stderr,"small fail\n");exit(1);} }
    if(t0>maxt0g)maxt0g=t0;
    ncert++; bydepth[j]++; if(hitlen-1>maxlen)maxlen=hitlen-1;
    // word string
    char w[200]; for(int i=1;i<hitlen;i++) w[i-1]=(hitpath[i].b>hitpath[i-1].b)?'I':'D'; w[hitlen-1]=0;
    if(out) fprintf(out,"%d %s %s %lld\n",j,s128(r),w,t0);
    hsh=(hsh^(U)r)*1099511628211ULL; hsh=(hsh^(U)j)*1099511628211ULL; for(int i=0;i<hitlen-1;i++) hsh=(hsh^(U)w[i])*1099511628211ULL;
    return;
  }
  if(j>=jmax){ nfail++; fprintf(stderr,"FAIL r=%s j=%d nodes=%lld\n",s128(r),j,nodes); return; }
  for(int d=0;d<3;d++) solve(r+p3[j]*d,j+1,jmax);
}
int main(int argc,char**argv){
  int E0=argc>1?atoi(argv[1]):2; int jmax=argc>2?atoi(argv[2]):24; cap=argc>3?atoll(argv[3]):200000;
  out=argc>4?fopen(argv[4],"w"):0;
  p3[0]=1; for(int i=1;i<70;i++)p3[i]=p3[i-1]*3; if(jmax>60){fprintf(stderr,"jmax>60\n");return 2;}
  MODE_E=E0;
  // m = 2^E w - 1, w odd, E>=E0, (m+1)/4 = 17 mod 243  <=> m = -1 mod 2^E0, m = 67 mod 243
  TM=(((I)1)<<E0)*243; 
  for(I x=67;;x+=243){ if((x+1)%(((I)1)<<E0)==0){TR=x;break;} }
  /* batch: classes "r j" from stdin; per-class line to stdout */
  { long long rr; int jj; while(scanf("%lld %d",&rr,&jj)==2){ long long f0=nfail,c0=ncert; solve((I)rr,jj,jmax); printf("CLASS %lld %d certs=%lld fails=%lld\n",rr,jj,ncert-c0,nfail-f0); fflush(stdout); if(out) fflush(out);} }
  printf("E0=%d target m = %llu mod %llu\n",E0,(U)TR,(U)TM);
  printf("certs=%lld fails=%lld small_checked=%lld max_t0=%lld maxwordlen=%d hash=%016llx\n",ncert,nfail,nsmall,maxt0g,maxlen,hsh);
  for(int j=1;j<70;j++) if(bydepth[j]) printf("depth %d: %lld\n",j,bydepth[j]);
  // measure check: sum 3^-j
  double mu=0; for(int j=1;j<70;j++){ double x=bydepth[j]; for(int i=0;i<j;i++)x/=3; mu+=x; } printf("measure=%.12f (want 2/3)\n",mu);
}
