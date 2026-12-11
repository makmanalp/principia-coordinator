// Lower-arm certificates on n-word prefixes (class a = 881 mod 2187: B=126874+314928s, c=118810+294912s).
// DFS over words of length ell with prefix 111011 and 2^j <= 3^{o_j}.  Leaf: r = n mod 2^ell.
// rB = (r+1)/4 mod 2^(ell-2);  rc = 118810 + 294912*s mod 2^(ell+9), s = (rB-126874)/16 * 19683^{-1} mod 2^(ell-6).
// cert(x-residue rho known mod 2^T): exists t<=T with 2*K*3^{o_t} <= 2^t and K*T^t(rho mod 2^t) <= 2^(t-1), K=196609.
// Then every X = rho mod 2^t with X <= B, B >= 2^t has T^t(X) <= B/K.
// Output per o=o_ell: total, Bcert, ccert, both.   usage: arms ell [print_examples]
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
#define K 196609ULL
int ell, omin[200], nex; u64 tot[200],gb[200],gc[200],gbb[200]; u64 inv;
int cert(u64 rho,int T){ u128 x=rho,p=1; for(int t=1;t<=T;t++){ if(x&1){x=(3*x+1)>>1;p*=3;} else x>>=1;
    if(t>=19 && 2*K*p <= (((u128)1)<<t)){ u128 low = x - p*(u128)(rho>>t); if(K*low <= (((u128)1)<<(t-1))) return t; } } return 0; }
void leaf(u64 r,int o){ tot[o]++; u64 mB=(((u64)1)<<(ell-2))-1; u64 rB=((r+1)>>2)&mB;
  int tb=cert(rB,ell-2);
  u64 ms=(((u64)1)<<(ell-6))-1; u64 s=(((rB-126874ULL)&mB)>>4)*inv & ms;
  u64 mc=(((u64)1)<<(ell+9))-1; u64 rc=(118810ULL+294912ULL*s)&mc;
  int tc=cert(rc,ell+9);
  gb[o]+=tb>0; gc[o]+=tc>0; if(tb&&tc){gbb[o]++; if(nex>0){nex--; printf("EX r=%llu ell=%d tB=%d tc=%d\n",r,ell,tb,tc);}} }
void rec(int j,u64 r,u128 x,u128 p,int o){ // T^j(r + 2^j q) = x + p q
  if(j==ell){leaf(r,o);return;}
  for(int b=0;b<2;b++){ if(j<6 && b!=("111011"[j]-'0')) continue;
    u64 r2=r; u128 x2=x; if((int)(x2&1)!=b){r2+=((u64)1)<<j; x2+=p;}
    u128 p2=p; int o2=o; if(b){x2=(3*x2+1)>>1;p2*=3;o2++;} else x2>>=1;
    if(o2>=omin[j+1]) rec(j+1,r2,x2,p2,o2); } }
int main(int argc,char**argv){ ell=atoi(argv[1]); nex=argc>2?atoi(argv[2]):0;
  {u128 t=1;int o=0; for(int j=0;j<120;j++){u128 pw=((u128)1)<<j; while(t<pw){t*=3;o++;} omin[j]=o;}}
  inv=1; for(int i=0;i<7;i++) inv*=2-19683ULL*inv;  // inverse of 3^9 mod 2^64
  rec(0,0,0,1,0);
  u64 a=0,b=0,c=0,d=0;
  for(int o=0;o<200;o++) if(tot[o]){printf("o %d tot %llu B %llu c %llu both %llu\n",o,tot[o],gb[o],gc[o],gbb[o]);a+=tot[o];b+=gb[o];c+=gc[o];d+=gbb[o];}
  printf("SUM ell %d tot %llu B %llu (%.5f) c %llu (%.5f) both %llu (%.6f)\n",ell,a,b,(double)b/a,c,(double)c/a,d,(double)d/a);
}
