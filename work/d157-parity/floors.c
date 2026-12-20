/* Dingus157: odd-share floors on the strict rows of n-166c8c7cee, worlds 3x+b.
   Written from the statements, not from anyone's code.
   Rows: 2^k<=t<2^(k+1), x=3t+c (c=2 if b=1 else 1), y=3x+2b, kept iff 1+O_i(y)-O_i(x)>0 for i=1..k.
   a = first time T^a y = 1, required a<=J=2N, N=floor(k/(2-log2 3)). Row counted if T^a x is not on the cycle of 1.
   B: T^a x in {x..T^(a-1)x}; E: otherwise. Window: states T^a x..T^(a+P-1) x, q = #odd.
   norep: these P states pairwise distinct and no B. Floor test Hi: q*log2(3) >= P - log2(T^a x) - cstar,
   cstar = sum_{i<P} log2(1+max(b,0)/(3(2i+1))).  Lemma W says norep => Hi (violations must be 0).
   Also the one-bit sums: odd count of T^a x on B rows and on E rows. usage: floors k b P */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 U;
static int b;
static inline U T(U n){ return (n&1)? (U)(((__int128)(3*n)+b)/2) : n/2; }
int main(int argc,char**argv){
  int k=atoi(argv[1]); b=atoi(argv[2]); int P=atoi(argv[3]);
  U M=(U)1<<k; int N=0; { U v=1,w=M; while(4*v<=3*w){v*=4;w*=3;N++;} } int J=2*N;
  U tc[64]; int tl=0; { U n=1; do{ tc[tl++]=n; n=T(n);}while(n!=1 && tl<64); }
  double g=(argc>4)?atof(argv[4]):log2(3.0), cstar=0; /* argv[4]: mutated constant for the negative control */ for(int i=0;i<P;i++) cstar+=log2(1.0+(b>0?b:0)/(3.0*(2*i+1)));
  int c=(b==1)?2:1; U *px=malloc(sizeof(U)*(J+P+2));
  long long strict=0,Bk=0,Ek=0,norep=0,viol=0, HiB=0,HiE=0,LoB=0,LoE=0, oddB=0,oddE=0, tgtwin=0, altB=0;
  double shB=0,shE=0;
  for(U t=M;t<2*M;t++){
    U x=3*t+c, y=3*x+2*b; int gap=1, ok=1, a=-1;
    for(int i=0;i<=J;i++){
      px[i]=x; if(y==1){a=i;break;}
      if(i<k){ gap+=(int)(y&1)-(int)(x&1); if(gap<=0){ok=0;break;} }
      x=T(x); y=T(y);
    }
    if(!ok) continue;
    /* strictness must be checked through k even if y hit 1 earlier: y cannot reach 1 before k (y>=2^k*9 halves at most k times) */
    strict++; if(a<0) continue;
    U s=px[a]; int in=0; for(int j=0;j<tl;j++) if(tc[j]==s) in=1; if(in) continue;
    int rep=0; for(int j=0;j<a;j++) if(px[j]==s){rep=1;break;}
    int q=0, dist=1, hitT=0; U z=s;
    for(int j=0;j<P;j++){ px[a+j]=z; q+=(int)(z&1); for(int u=0;u<tl;u++) if(tc[u]==z) hitT=1; z=T(z); if(z>>120){fprintf(stderr,"overflow\n");return 3;} }
    /* a repeat inside the window exists iff the last window state equals an earlier one (the orbit is deterministic) */
    if(!rep) for(int u=0;u<P-1;u++) if(px[a+u]==px[a+P-1]){dist=0;break;}
    int hi = q*g >= P - log2((double)s) - cstar;
    if(rep){Bk++; oddB+=(int)(s&1); shB+=(double)q/P; if(hi)HiB++; else LoB++; }
    else   {Ek++; oddE+=(int)(s&1); shE+=(double)q/P; if(hi)HiE++; else LoE++; if(hitT)tgtwin++;
            if(dist){ norep++; if(!hi) viol++; } }
  }
  printf("k=%d b=%+d J=%d P=%d strict=%lld B=%lld E=%lld | B: Hi=%lld Lo=%lld bit=%.4f share=%.4f | E: Hi=%lld Lo=%lld (reach target in window %lld) norep=%lld viol=%lld bit=%.4f share=%.4f\n",
    k,b,J,P,strict,Bk,Ek,HiB,LoB,Bk?(double)oddB/Bk:0,Bk?shB/Bk:0,HiE,LoE,tgtwin,norep,viol,Ek?(double)oddE/Ek:0,Ek?shE/Ek:0);
  return 0;
}
