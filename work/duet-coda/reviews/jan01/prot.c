// Coda's exact replay for n-2fe90436b8 (own code). Shortcut T(x)=x/2 or (3x+1)/2.
// Process starts w=1,2,... in order; visited = union of full orbits of smaller starts.
// Source: x in [X,2X) protected to n iff its states 0..n are all new. Record T^n x mod D.
// Target: Y in [X,2X) first visited by start c(Y) at step l(Y). Record l(Y), Y mod D.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t *tab; static uint64_t mask;
static inline uint64_t h64(uint64_t x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}
static inline int ins(uint64_t v){ // returns 1 if newly inserted, 0 if present
  uint64_t i=h64(v)&mask; for(;;){ uint64_t t=tab[i]; if(t==0){tab[i]=v;return 1;} if(t==v) return 0; i=(i+1)&mask; } }
#define NMAX 96
static const int Ds[]={1,2,4,8,16,5,7,11}; enum{ND=8};
static uint64_t src[NMAX][ND][16], tgt[NMAX][ND][16];
int main(int argc,char**argv){
  int B=atoi(argv[1]); int logcap=atoi(argv[2]);
  uint64_t X=1ULL<<B, cap=1ULL<<logcap; mask=cap-1;
  tab=calloc(cap,8); if(!tab){fprintf(stderr,"alloc fail\n");return 1;}
  uint64_t used=0;
  for(uint64_t w=1; w<2*X; w++){
    uint64_t v=w; int j=0; int insrc=(w>=X);
    for(;;){
      if(!ins(v)) break; used++;
      if(used*10>cap*7){fprintf(stderr,"table full at w=%llu\n",(unsigned long long)w);return 2;}
      if(j<NMAX){
        if(insrc) for(int d=0;d<ND;d++) src[j][d][v%Ds[d]]++;
        if(v>=X && v<2*X) for(int d=0;d<ND;d++) tgt[j][d][v%Ds[d]]++;
      }
      v = (v&1)? (3*v+1)/2 : v/2; j++;
    }
  }
  printf("B %d used %llu\n",B,(unsigned long long)used);
  for(int n=0;n<NMAX;n++){
    if(src[n][0][0]==0 && tgt[n][0][0]==0) continue;
    printf("n %d src %llu tgt %llu",n,(unsigned long long)src[n][0][0],(unsigned long long)tgt[n][0][0]);
    for(int d=1;d<ND;d++){ printf(" | D%d s",Ds[d]); for(int z=0;z<Ds[d];z++) printf(" %llu",(unsigned long long)src[n][d][z]);
      printf(" t"); for(int z=0;z<Ds[d];z++) printf(" %llu",(unsigned long long)tgt[n][d][z]); }
    printf("\n");
  }
  return 0;
}
