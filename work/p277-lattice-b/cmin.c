/* Fast census, checked against cmin_ref.py: for each (S,K) with 3^K<2^S<4^K,
   min over primitive words of c(w)=D/gcd(D,R_w), restricted to c<=CMAX,
   count of primitive words (t_0=0 representatives) with c<=CMAX, and the
   min-c word.  Usage: ./cmin SMIN SMAX CMAX */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int S,K,nc; static u64 D, p2[64], p3[64], cs[4096], es[4096];
static u64 bestc, bestw, cnt;
static int primitive(u64 w){ for(int p=1;p<S;p++) if(S%p==0){ u64 m=(1ULL<<S)-1;
  u64 r=((w>>p)|(w<<(S-p)))&m; if(r==w) return 0;} return 1; }
static void rec(int i,int last,u64 r,u64 w){
  if(i==K){ for(int j=0;j<nc;j++) if(r%es[j]==0){ if(cs[j]<bestc||1){ if(primitive(w)){cnt++; if(cs[j]<bestc){bestc=cs[j];bestw=w;}} } break; } return; }
  int left=K-i; for(int t=last+1;t<=S-left;t++){ u64 nr=(r+(u64)((u128)p3[K-1-i]*p2[t]%D))%D; rec(i+1,t,nr,w|(1ULL<<t)); } }
int main(int argc,char**argv){ int smin=atoi(argv[1]),smax=atoi(argv[2]); u64 cmax=strtoull(argv[3],0,10);
 for(S=smin;S<=smax;S++) for(K=1;K<S;K++){ u128 t2=(u128)1<<S,t3=1; for(int j=0;j<K;j++) t3*=3; u128 t4=(u128)1<<(2*K);
  if(!(t3<t2 && t2<t4)) continue; D=(u64)(t2-t3);
  nc=0; for(u64 c=1;c<=cmax&&c<=D;c++) if(D%c==0){cs[nc]=c;es[nc]=D/c;nc++;} /* ascending c: first hit = min c */
  p2[0]=1%D; for(int j=1;j<64;j++) p2[j]=(u64)((u128)p2[j-1]*2%D); p3[0]=1%D; for(int j=1;j<64;j++) p3[j]=(u64)((u128)p3[j-1]*3%D);
  bestc=~0ULL; bestw=0; cnt=0; rec(1,0,p3[K-1]%D,1ULL);
  printf("%d %d %llu ",S,K,D); if(cnt) printf("%llu %llu ",bestc,cnt); else printf(">%llu 0 ",cmax);
  for(int j=0;j<S&&cnt;j++) if(bestw>>j&1) printf("%d,",j); printf("\n"); fflush(stdout);} return 0; }
