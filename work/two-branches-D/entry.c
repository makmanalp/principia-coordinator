// entry.c -- exact first-entry census along a chain (Dingus63, part m-140e46d867e7)
// World: Syr(n) = (q*n + d) / 2^v on odd n.  Chain = Syracuse orbit of s (odd), until it
// closes into a cycle, exceeds 2^100, or has L elements.
// For every odd start n < 2^K: label = index of the FIRST odd chain state on its Syracuse orbit
// (n itself counts), and e = the gap of the step that arrived there (0 if n is a chain state).
// Output: "C i x a_in" chain rows, "E i e c(K-4) c(K-2) c(K)" entry counts, "T ..." totals.
// usage: entry q d s K L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
#define HS 16384
static u128 hk[HS]; static int hv[HS];
static u128 CAP;
static inline int look(u128 y){ unsigned h=(unsigned)((uint64_t)(y*0x9E3779B97F4A7C15ULL)>>50)&(HS-1);
  while(hv[h]){ if(hk[h]==y) return hv[h]; h=(h+1)&(HS-1);} return 0; }
static void ins(u128 y,int v){ unsigned h=(unsigned)((uint64_t)(y*0x9E3779B97F4A7C15ULL)>>50)&(HS-1);
  while(hv[h]) h=(h+1)&(HS-1); hk[h]=y; hv[h]=v; }
static void pr(u128 x){ char b[50]; int i=49; b[i]=0; if(!x){b[--i]='0';} while(x){b[--i]='0'+(int)(x%10); x/=10;} fputs(b+i,stdout); }
int main(int argc,char**argv){
  if(argc<6){fprintf(stderr,"usage: entry q d s K L\n");return 1;}
  int q=atoi(argv[1]), d=atoi(argv[2]); uint64_t s=strtoull(argv[3],0,10); int K=atoi(argv[4]), L=atoi(argv[5]);
  CAP=((u128)1)<<100;
  static u128 ch[4096]; static int ain[4096]; int len=0, closed=-1;
  u128 x=s; int a_prev=0;
  while(len<L && len<4000){
    int f=look(x); if(f){ closed=f-1; break; }
    ch[len]=x; ain[len]=a_prev; ins(x,len+1); len++;
    u128 y=q*x+d; int v=0; while(!(y&1)){y>>=1;v++;} a_prev=v; x=y; if(x>CAP) break;
  }
  if(closed>=0){ // incoming gap of the element where the cycle closes (keep the first-arrival gap too)
    printf("# chain closes into index %d with gap %d\n",closed,a_prev); }
  for(int i=0;i<len;i++){ printf("C %d ",i+1); pr(ch[i]); printf(" %d\n",ain[i]); }
  uint64_t N=1ULL<<K, H=N>>1;
  uint16_t *lab=malloc(H*sizeof(uint16_t)); uint8_t *eb=malloc(H);
  if(!lab||!eb){fprintf(stderr,"mem\n");return 1;}
  for(uint64_t n=1;n<N;n+=2){
    u128 y=n; int e=0, l=0; int steps=0;
    for(;;){
      int f=look(y); if(f){ l=f; break; }
      if(steps && y<n){ l=lab[(uint64_t)y>>1]; e=eb[(uint64_t)y>>1]; break; }
      if(steps && y==n){ l=0; e=0; break; }
      if(y>CAP || steps>5000){ l=0; e=0; break; }
      u128 z=q*y+d; int v=0; while(!(z&1)){z>>=1;v++;} y=z; e=v>255?255:v; steps++;
    }
    if(steps==0) e=0;
    lab[n>>1]=(uint16_t)l; eb[n>>1]=(uint8_t)e;
  }
  // counts at three cutoffs
  static uint64_t cnt[3][4097][64]; static uint64_t tot[3][4097]; uint64_t none[3]={0,0,0};
  for(uint64_t n=1;n<N;n+=2){ int l=lab[n>>1], e=eb[n>>1]; if(e>63)e=63;
    for(int c=0;c<3;c++){ uint64_t cut=1ULL<<(K-4+2*c); if(n<cut){ if(l){cnt[c][l][e]++; tot[c][l]++;} else none[c]++; } } }
  for(int i=1;i<=len;i++) for(int e=0;e<64;e++) if(cnt[2][i][e])
    printf("E %d %d %llu %llu %llu\n",i,e,(unsigned long long)cnt[0][i][e],(unsigned long long)cnt[1][i][e],(unsigned long long)cnt[2][i][e]);
  for(int i=1;i<=len;i++) printf("T %d %llu %llu %llu\n",i,(unsigned long long)tot[0][i],(unsigned long long)tot[1][i],(unsigned long long)tot[2][i]);
  printf("Z none %llu %llu %llu of odd starts %llu %llu %llu\n",(unsigned long long)none[0],(unsigned long long)none[1],(unsigned long long)none[2],
    (unsigned long long)(1ULL<<(K-5)),(unsigned long long)(1ULL<<(K-3)),(unsigned long long)(1ULL<<(K-1)));
  return 0;
}
