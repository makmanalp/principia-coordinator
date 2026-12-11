// gate-free cells of B=244+576t: T^m(B)=T^m(9B-1), oddc(B)=oddc(9B-1)+2, m=d+6, cell t mod 2^d. Exact, DFS over unclosed residues.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int D; static long cnt[64]; static FILE*out; static long cnt3[64][3];
static int ok(int d,u64 r){ int m=d+6; u128 x=244+(u128)576*r,y=9*x-1; int a=0,b=0;
  for(int j=0;j<m;j++){ if(x&1){x=(3*x+1)>>1;a++;}else x>>=1; if(y&1){y=(3*y+1)>>1;b++;}else y>>=1; }
  return x==y && a==b+2; }
static void rec(int d,u64 r){ if(ok(d,r)){cnt[d]++; cnt3[d][r%3]++; if(d<=20) fprintf(out,"%d %llu\n",d,r); return;} if(d<D){rec(d+1,r);rec(d+1,r+((u64)1<<d));} }
int main(int c,char**v){ D=atoi(v[1]); out=fopen(v[2],"w"); rec(0,0); double tot=0; 
  for(int d=0;d<=D;d++){ double s=(double)cnt[d]/(double)((u64)1<<d); tot+=s; printf("d=%2d m=%2d cells=%9ld share=%.8f cum=%.8f  num/2^%d cum-num=?\n",d,d+6,cnt[d],s,tot,d);} 
  // exact cum numerator over 2^D
  u64 num=0; for(int d=0;d<=D;d++) num+= (u64)cnt[d]<<(D-d); printf("EXACT %llu / 2^%d\n",num,D); return 0; }
