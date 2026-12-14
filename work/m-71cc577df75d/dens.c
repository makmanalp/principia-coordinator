// Dingus57, part m-71cc577df75d: exact predecessor counts for prescribed targets.
// Modes: w1 K  (3x+1, odd n<2^K, targets 1,5,7,11, with and without Lau's two clocks)
//        w5 K  (3x+5, odd n<2^K, which cycle; clocks to the cycle minimum)
//        f5 K  (5x+1, odd n<2^K, targets 1,13,17 (cycle minima) and 7; cap 2^100)
//        mc B S (3x+1, S seeded random odd n in [2^(B-1),2^B), same statistics)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static const long double CO=10.46L, CS=3.4881L;
static inline int clk(long double n, long double t, long o, long s){ // Lean: r<=floor_+(c*log(n/t))
  long double L=logl(n/t); long double bo=floorl(CO*L), bs=floorl(CS*L); if(bo<0)bo=0; if(bs<0)bs=0;
  return (o<=bo?1:0)|(s<=bs?2:0); }
static u64 sm; static u64 rnd(void){ u64 z=(sm+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31);}
// 3x+1: fills res[t][0]=visits, [1]=visits with both clocks, [2]=ordinary clock only ; t index 0..3 for 1,5,7,11
static void orbit31(u128 n, int out[4][3]){
  static const int T[4]={1,5,7,11}; u128 x=n; long o=0,s=0; memset(out,0,sizeof(int)*12);
  long double nd=(long double)n;
  for(;;){
    if(x<12){ for(int i=0;i<4;i++) if(x==(u128)T[i] && !out[i][0]){ out[i][0]=1; int c=clk(nd,T[i],o,s); out[i][1]=(c==3); out[i][2]=(c&1);} }
    if(x==1) return;
    u128 y=3*x+1; int a=__builtin_ctzll((u64)y); if(a==64){ y>>=64; a=__builtin_ctzll((u64)y);} // a<64 in practice
    y>>=a; x=y; o+=1+a; s+=1;
    if(s>1000000){ fprintf(stderr,"cap\n"); exit(2);} }
}
int main(int argc,char**argv){
  if(argc<3) return 1; int K=atoi(argv[2]);
  if(!strcmp(argv[1],"w1")){
    u64 c[4][3]; memset(c,0,sizeof c); int out[4][3];
    printf("k | t=1 all, both clocks, ord clock | t=5 visits, clocks | t=7 visits, clocks | t=11 visits, clocks  (counts over odd n<2^k)\n");
    u64 n=1; for(int k=4;k<=K;k++){ u64 N=1ULL<<k; for(;n<N;n+=2){ orbit31(n,out); for(int i=0;i<4;i++)for(int j=0;j<3;j++)c[i][j]+=out[i][j]; }
      if(k>=8){ printf("%d | %llu %llu %llu | %llu %llu | %llu %llu | %llu %llu\n",k,c[0][0],c[0][1],c[0][2],c[1][0],c[1][1],c[2][0],c[2][1],c[3][0],c[3][1]); fflush(stdout);} }
  } else if(!strcmp(argv[1],"mc")){
    int B=K; long S=atol(argv[3]); sm=0x5EEDULL*B; u64 c[4][3]; memset(c,0,sizeof c); int out[4][3];
    for(long i=0;i<S;i++){ u128 n=rnd(); if(B>64) n=(n<<64)|rnd(); n&=(((u128)1)<<B)-1; n|=((u128)1)<<(B-1); n|=1; orbit31(n,out); for(int a=0;a<4;a++)for(int j=0;j<3;j++)c[a][j]+=out[a][j]; }
    printf("mc B=%d S=%ld | t=1 %llu %llu %llu | t=5 %llu %llu | t=7 %llu %llu | t=11 %llu %llu\n",B,S,c[0][0],c[0][1],c[0][2],c[1][0],c[1][1],c[2][0],c[2][1],c[3][0],c[3][1]);
  } else if(!strcmp(argv[1],"w5")){
    static const u64 M[6]={1,5,19,23,187,347}; u64 c[6][2]; memset(c,0,sizeof c); u64 unres=0, v13=0;
    printf("k | per cycle minimum 1,5,19,23,187,347: reaches, reaches within both clocks | visits 13 | unresolved\n");
    u64 n=1; for(int k=4;k<=K;k++){ u64 N=1ULL<<k; for(;n<N;n+=2){ u128 x=n; long o=0,s=0; int hit=-1, saw13=0;
        for(;;){ if(x==13) saw13=1; if(x<348){ for(int i=0;i<6;i++) if(x==M[i]) hit=i; if(hit>=0) break; }
          u128 y=3*x+5; int a=__builtin_ctzll((u64)y); y>>=a; x=y; o+=1+a; s++; if(s>200000) break; }
        if(hit<0) unres++; else { c[hit][0]++; if(clk((long double)n,(long double)M[hit],o,s)==3) c[hit][1]++; } v13+=saw13; }
      if(k>=8){ printf("%d |",k); for(int i=0;i<6;i++) printf(" %llu %llu |",c[i][0],c[i][1]); printf(" %llu | %llu\n",v13,unres); fflush(stdout);} }
  } else if(!strcmp(argv[1],"f5")){
    u64 c1=0,c13=0,c17=0,c7=0,esc=0,unres=0; u128 CAP=((u128)1)<<100;
    printf("k | reach cycle{1,3} | reach cycle min 13 | reach cycle min 17 | visits 7 | exceeded 2^100 | unresolved   (odd n<2^k)\n");
    u64 n=1; for(int k=4;k<=K;k++){ u64 N=1ULL<<k; for(;n<N;n+=2){ u128 x=n; long s=0; int saw7=0, r=0;
        for(;;){ if(x==7) saw7=1; if(x==1||x==3){r=1;break;} if(x==13||x==33||x==83){r=2;break;} if(x==17||x==27||x==43){r=3;break;} if(x>CAP){r=4;break;}
          u128 y=5*x+1; int a=__builtin_ctzll((u64)y); if(a==64){y>>=64; a=__builtin_ctzll((u64)y);} y>>=a; x=y; s++; if(s>200000){r=5;break;} }
        c7+=saw7; if(r==1)c1++; else if(r==2)c13++; else if(r==3)c17++; else if(r==4)esc++; else unres++; }
      if(k>=8){ printf("%d | %llu | %llu | %llu | %llu | %llu | %llu\n",k,c1,c13,c17,c7,esc,unres); fflush(stdout);} }
  }
  return 0; }
