#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef long long i64;
int Q;
int Fq(u64 u){ u64 y=u; for(int s=0;s<4000;s++){ int v=__builtin_ctzll(y); if((y>>v)==1) return 1; i64 z=3*(i64)y+(i64)Q*(1LL<<v); if(z&3) return 0; y=z/4; if(y>(1ULL<<58)) return 0;} return 0; }
int main(int c,char**v){ Q=atoi(v[1]); int lg=atoi(v[2]); int M=atoi(v[3]); u64 N=1ULL<<lg; long cnt[64]={0}; long odd=0; for(u64 u=1;u<=N;u+=2){ odd++; if(Fq(u)) cnt[u%M]++; }
 long tot=0; for(int r=0;r<M;r++) tot+=cnt[r]; printf("q=%d N=2^%d survivors=%ld of %ld odd (frac %.4f); share by residue mod %d:",Q,lg,tot,odd,(double)tot/odd,M); for(int r=0;r<M;r++) printf(" %d:%.4f",r,(double)cnt[r]/tot); printf("\n"); }
