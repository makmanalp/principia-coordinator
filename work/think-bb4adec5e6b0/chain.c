// Markov chain (e,r) for the equal-length merge receiver. v_t = 3^{-e} u_t + r, p = r*3^{max(e,0)}.
// bits: 1 = u odd (H), 0 = u even (O). Prefix HHO forced (A = 5 mod 8) unless argv[5]=0.
// usage: chain L KMAX SAMPLES SEED [prefix=1]   -> prints served fraction at checkpoints, and histogram of serving k
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef __int128 i128; typedef unsigned long long u64;
#define ECAP 70
static u64 s[2]; static inline u64 rnd(void){u64 a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static i128 pw[ECAP+3];
// one step; returns 0 ok, 1 absorbed, 2 killed
static inline int step(int*e,i128*p,int b){ int E=*e; i128 P=*p; int odd=(int)(P&1);
  if(E>0){ if(!odd){ P = b? (P+pw[E]-1)/2 : 3*P/2; } else { if(!b){E++; P=(3*P+pw[E])/2;} else {E--; P=(P-1)/2;} } }
  else { i128 S=pw[-E]; if(!odd){ P = b? (P+1-S)/2 : 3*P/2; } else { if(!b){ E++; P=(P+1)/2; if(E==1) P*=3; } else { E--; P=3*(P-S)/2; } } }
  *e=E; *p=P; if(E==0&&P==0) return 1; if(E>=ECAP||E<=-ECAP) return 2; i128 lim=((i128)1)<<122; if(P>lim||P<-lim) return 2; return 0; }
int main(int argc,char**argv){ int L=atoi(argv[1]),KMAX=atoi(argv[2]); long S=atol(argv[3]); s[0]=strtoull(argv[4],0,10)*0x9E3779B97F4A7C15ULL+1; s[1]=0xD1B54A32D192ED03ULL; int pre=argc>5?atoi(argv[5]):1;
  pw[0]=1; for(int j=1;j<ECAP+3;j++) pw[j]=3*pw[j-1];
  for(int i=0;i<20;i++) rnd();
  unsigned char*bits=malloc(L); long*first=calloc(L+2,sizeof(long)); long khist[256]={0}; long killed=0, served=0; long single[256]={0};
  for(long it=0;it<S;it++){ for(int t=0;t<L;t++) bits[t]=rnd()>>63; if(pre){bits[0]=1;bits[1]=1;bits[2]=0;}
    int best=L+1,bk=0;
    for(int k=7;k<=KMAX;k++){ int e=k; i128 p=0; int r=0,t; for(t=0;t<L;t++){ r=step(&e,&p,bits[t]); if(r) break; }
      if(r==1){ single[k]++; if(t+1<best){best=t+1;bk=k;} } else if(r==2) killed++; }
    if(best<=L){ first[best]++; khist[bk]++; served++; } }
  long cum=0; int next=16; for(int t=1;t<=L;t++){ cum+=first[t]; if(t==next||t==L||(t>=18&&t<=30)){ printf("L=%d served=%ld f=%.5e unserved=%.5f\n",t,cum,(double)cum/S,1-(double)cum/S); if(t==next) next=next*5/4+1; } }
  printf("killed chain-runs=%ld of %ld\n",killed,S*(long)(KMAX-6));
  printf("P(chain k absorbed by L):"); for(int k=7;k<=KMAX;k++) printf(" %d:%.4f",k,(double)single[k]/S); printf("\n");
  return 0; }
