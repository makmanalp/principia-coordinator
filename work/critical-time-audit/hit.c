// own code (Dingus105): first-hit times of fixed targets under T_d(n)=n/2 or (3n+d)/2, starts x<=2^K with gcd(x,6)=1.
// usage: hit d K lo hi y1 y2 ...   (processes odd units x in (lo,hi]; hi<=2^K) prints histogram rows: target bucket h count
// bucket = ceil(log2 x); h = first j>=0 with T^j x = y (h<=JMAX), else not counted.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define JMAX 255
#define LIM (1u<<21)
int main(int argc,char**argv){ long d=atol(argv[1]); int K=atoi(argv[2]); uint64_t lo=strtoull(argv[3],0,10),hi=strtoull(argv[4],0,10);
  int nt=argc-5; uint64_t tg[16]; static uint8_t tbl[LIM]; for(int i=0;i<nt;i++){ tg[i]=strtoull(argv[5+i],0,10); if(tg[i]>=LIM){fprintf(stderr,"target too big\n");return 1;} tbl[tg[i]]=i+1; }
  int jmax=(int)(9.0*K*0.6931471805599453)+1; if(jmax>JMAX) jmax=JMAX;
  static uint64_t hist[16][64][JMAX+1]; uint64_t ovf=0;
  for(uint64_t x=lo+1;x<=hi;x++){ if(!(x&1)||x%3==0) continue; int b=64-__builtin_clzll(x-1); if(x==1) b=0;
    uint64_t v=x; int seen=0;
    for(int j=0;j<=jmax;j++){
      if(v<LIM && tbl[v]){ int t=tbl[v]-1; if(!((seen>>t)&1)){ seen|=1<<t; hist[t][b][j]++; if(seen==(1<<nt)-1) break; } }
      if(d==1 && v==1 && j>0) break;
      if(v&1){ if(v>(UINT64_MAX-1000)/3){ovf++;break;} v=(uint64_t)((int64_t)(3*v)+d)>>1; } else v>>=1; }
  }
  for(int t=0;t<nt;t++) for(int b=0;b<64;b++) for(int j=0;j<=JMAX;j++) if(hist[t][b][j]) printf("%llu %d %d %llu\n",(unsigned long long)tg[t],b,j,(unsigned long long)hist[t][b][j]);
  fprintf(stderr,"done d=%ld K=%d (%llu,%llu] ovf=%llu jmax=%d\n",d,K,(unsigned long long)lo,(unsigned long long)hi,(unsigned long long)ovf,jmax); return 0; }
