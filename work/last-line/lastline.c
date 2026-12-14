/* lastline.c  --  exact class forest for Pair_a(n): P(1+3^a n) <-> P(2+3^a n)
 * under the shortcut map T_D(x) = x/2 (x even), (3x+D)/2 (x odd).   Stdlib C, __int128.
 *
 * Node at depth k = class n = d + 2^k w (0 <= d < 2^k).  Both arms are followed k forced
 * steps:  A = al + 3^(a+i) w,  B = be + 3^(a+j) w.   Leaf types:
 *   MERGE  : A == B as forms.
 *   PAIR   : (A,B) = (T^p(Y'), T^p(Y'+s)), s = +-1, for a form Y' found by p <= pmax backward
 *            steps from A; pays by Pair(m'), m' = min(Y',Y'+s)-1, if m' < m = 3^a n on the whole
 *            class (and, grammar LINE, 3^a | m').
 *   CENTRE : (D=1) both arms sit on the cycle shadow, A = z1 + 3^e1 w, B = z2 + 3^e2 w,
 *            z in {1,2}; pays by the chain F(M)-Pair(2M)-F(2M)-Pair(3M)-F(3M)..., all indices
 *            below m (and, grammar LINE, all divisible by 3^a).   w = 0 is the centre itself.
 * Output: per depth k the integer number of classes mod 2^k closed by each type, and open.
 * usage: lastline a D K grammar(0=LINE,1=ANY,2=MERGE only) pmax dumpdepth > table ; leaves to stderr
 */
#include <stdio.h>
#include <stdlib.h>
typedef __int128 I;
typedef struct { I mu, sig; } form;
static int a, D, K, GR, PMAX, DUMP;
static I P3[80];
static unsigned long long cnt[4][64];   /* 0 merge 1 pair 2 centre ; leaves by depth */
static unsigned long long opn[64];
static void pr(I x){ if(x<0){fputc('-',stderr);x=-x;} char b[50];int n=0; if(x==0)b[n++]='0'; while(x>0){b[n++]='0'+(int)(x%10);x/=10;} while(n--)fputc(b[n],stderr); }

static int fwd(form *x, int steps){           /* forced steps on the class */
  for(int s=0;s<steps;s++){
    if(x->sig & 1) return 0;
    if(x->mu & 1){ x->mu=(3*x->mu+D)/2; x->sig=3*(x->sig/2);} else { x->mu/=2; x->sig/=2; }
  }
  return 1;
}
/* result of a successful pair test */
static int best_p, best_s; static form best_m;
static int try_pair(form Y, int steps, form V, I mrep, I msig, int w0){
  for(int s=-1;s<=1;s+=2){
    form Z=Y; Z.mu+=s;
    if(!fwd(&Z,steps)) continue;
    if(Z.mu!=V.mu || Z.sig!=V.sig) continue;
    form m; m.mu=(s>0?Y.mu:Y.mu-1)-1; m.sig=Y.sig;
    if(m.mu<0) continue;
    if(GR==0 && (m.mu%P3[a]!=0 || m.sig%P3[a]!=0)) continue;
    if(m.sig>msig) continue;
    if(!(m.mu+m.sig*w0 < mrep+msig*w0)) continue;
    best_p=steps; best_s=s; best_m=m; return 1;
  }
  return 0;
}
static int back(form X, int steps, form V, I mrep, I msig, int w0){
  if(try_pair(X,steps,V,mrep,msig,w0)) return 1;
  if(steps==PMAX) return 0;
  form X2={2*X.mu,2*X.sig};
  if(back(X2,steps+1,V,mrep,msig,w0)) return 1;
  I t=2*X.mu-D;
  if(t%3==0 && X.sig%3==0){
    form X3={t/3,2*(X.sig/3)};
    if(X3.mu&1) if(back(X3,steps+1,V,mrep,msig,w0)) return 1;
  }
  return 0;
}
static void dump(const char*ty,int k,unsigned long long d,int i,int j,I al,I be){
  fprintf(stderr,"%s %d %llu %d %d ",ty,k,d,i,j); pr(al); fputc(' ',stderr); pr(be);
}
static void node(int k, unsigned long long d, I al, I be, int i, int j){
  if(k>=1){
    if(i==j && al==be){ cnt[0][k]++; if(k<=DUMP){dump("MERGE",k,d,i,j,al,be);fputc('\n',stderr);} return; }
    I msig=P3[a]*((I)1<<k), mrep=P3[a]*(I)d; int w0=(d==0);
    form U={al,P3[a+i]}, V={be,P3[a+j]};
    if(GR!=2 && back(U,0,V,mrep,msig,w0)){
      cnt[1][k]++;
      if(k<=DUMP){dump("PAIR",k,d,i,j,al,be); fprintf(stderr," p=%d s=%d m'=",best_p,best_s); pr(best_m.mu); fputc('+',stderr); pr(best_m.sig); fputs("w\n",stderr);}
      return;
    }
    if(GR!=2 && D==1 && (al==1||al==2) && (be==1||be==2)){
      int e1=a+i,e2=a+j, ok=1, c1,f1,c2,f2;
      if(al==1){c1=1;f1=e1;} else { if(e1<1) ok=0; c1=2;f1=e1-1; }
      if(be==1){c2=1;f2=e2;} else { if(e2<1) ok=0; c2=2;f2=e2-1; }
      if(ok){
        int k1=2*f1+c1-1,k2=2*f2+c2-1, flo=(k1<k2?f1:f2), ctop=(k1<k2?c2:c1), ftop=(k1<k2?f2:f1);
        I top=ctop*P3[ftop];
        if(k1!=k2 && (GR==1 || flo>=a) && top<=msig && (d>0 || top<msig)){
          cnt[2][k]++;
          if(k<=DUMP){dump("CENTRE",k,d,i,j,al,be); fprintf(stderr," pairs=%d top=%d*3^%d\n",abs(k1-k2),ctop,ftop);}
          return;
        }
      }
    }
  }
  if(k==K){ opn[k]++; return; }
  for(int b=0;b<2;b++){
    I x=al+(b?P3[a+i]:0), y=be+(b?P3[a+j]:0); int i2=i,j2=j;
    if(x&1){x=(3*x+D)/2;i2++;} else x/=2;
    if(y&1){y=(3*y+D)/2;j2++;} else y/=2;
    node(k+1, d+((unsigned long long)b<<k), x, y, i2, j2);
  }
}
int main(int argc,char**argv){
  a=atoi(argv[1]);D=atoi(argv[2]);K=atoi(argv[3]);GR=atoi(argv[4]);PMAX=atoi(argv[5]);DUMP=argc>6?atoi(argv[6]):0;
  P3[0]=1; for(int t=1;t<80;t++)P3[t]=3*P3[t-1];
  node(0,0,1,2,0,0);
  printf("# a=%d D=%d K=%d grammar=%s pmax=%d ; integer counts of classes mod 2^k (all n, incl. 4|n)\n",a,D,K,GR==2?"MERGEONLY":GR?"ANY":"LINE",PMAX);
  printf("# k merge pair centre open total\n");
  unsigned long long cm=0,cp=0,cc=0;
  for(int k=1;k<=K;k++){
    cm=2*cm+cnt[0][k]; cp=2*cp+cnt[1][k]; cc=2*cc+cnt[2][k];
    unsigned long long tot=1ULL<<k;
    printf("%d %llu %llu %llu %llu %llu\n",k,cm,cp,cc,tot-cm-cp-cc,tot);
  }
  printf("# open at K (direct count) %llu\n",opn[K]);
  return 0;
}
