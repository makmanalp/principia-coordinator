// Dingus57: dyadic-block form of Hart's (33) (n-fdcbcf6843): for a set E with finitely many defects,
// D_k(q,b) = sum_{x in E, 2^k < x <= 2^(k+1), x = b mod q} 1/x - (1/q) sum_{x in E, 2^k < x <= 2^(k+1)} 1/x  should tend to 0 faster than any power of 1/k.
// mode 1: 3x+1, E = {x : orbit visits 5} (one defect, x=5).  mode 5: 3x+5, E = basin of the cycle {1} (invariant).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
int main(int argc,char**argv){ int mode=atoi(argv[1]), K=atoi(argv[2]); u64 N=1ULL<<K; unsigned char*E=malloc(N>>1);
  for(u64 n=1;n<N;n+=2){ u128 x=n; int e=0;
    if(mode==1){ for(;;){ if(x==5){e=1;break;} if(x==1)break; x=3*x+1; x>>=__builtin_ctzll((u64)x);} }
    else { for(;;){ if(x==1){e=1;break;} if(x==5||x==19||x==23||x==187||x==347)break; x=3*x+5; x>>=__builtin_ctzll((u64)x);} }
    E[n>>1]=e; }
  static const int Q[4]={3,5,7,9};
  for(int k=8;k<K;k++){ long double tot=0, cl[4][9]={{0}}; for(u64 x=(1ULL<<k)+1;x<=(1ULL<<(k+1));x++){ u64 m=x>>__builtin_ctzll(x); if(m<N && E[m>>1]){ long double r=1.0L/x; tot+=r; for(int i=0;i<4;i++) cl[i][x%Q[i]]+=r; } }
    printf("k=%d total=%.6Lf |",k,tot); for(int i=0;i<4;i++){ long double mx=0; for(int b=0;b<Q[i];b++){ long double d=fabsl(cl[i][b]-tot/Q[i]); if(d>mx)mx=d;} printf(" q=%d max|D|=%.2Le",Q[i],mx);} printf("\n"); }
  return 0; }
