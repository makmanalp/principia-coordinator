// Exact backward-tree search from U: x->2x (halving step of the forward orbit), x->(2x-1)/3 if x%3==2.
// Visits every node at depth <= J whose path uses <= E0 doublings; reports any node x <= Y (=floor(B/K)).
// usage: tree params.txt J E0
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N 24
typedef struct { uint32_t l[N]; } big;
static big Y, CAP; static int SCAP=-1; static int J,E0; static unsigned long long nodes=0, found=0, maxdepth=0, hist[4096];
static int cmp(const big*a,const big*b){ for(int i=N-1;i>=0;i--){ if(a->l[i]!=b->l[i]) return a->l[i]<b->l[i]?-1:1;} return 0; }
static int mod3(const big*a){ uint64_t s=0; for(int i=0;i<N;i++) s+=a->l[i]; return (int)(s%3); }
static void dbl(const big*a,big*r){ uint32_t c=0; for(int i=0;i<N;i++){ uint32_t v=a->l[i]; r->l[i]=(v<<1)|c; c=v>>31; } if(c){fprintf(stderr,"overflow\n");exit(2);} }
static void oddback(const big*a,big*r){ big t; dbl(a,&t); // t=2a, subtract 1 (t even so no borrow beyond limb0)
  {int i=0; while(t.l[i]==0){t.l[i]=0xffffffffu;i++;} t.l[i]-=1;} uint64_t rem=0; for(int i=N-1;i>=0;i--){ uint64_t cur=(rem<<32)|t.l[i]; r->l[i]=(uint32_t)(cur/3); rem=cur%3; } if(rem){fprintf(stderr,"div\n");exit(3);} }
static void rec(const big*x,int d,int e){
  nodes++; if((unsigned)d>maxdepth) maxdepth=d; hist[e]++;
  if(cmp(x,&Y)<=0){ found++; printf("FOUND depth %d evens %d\n",d,e); fflush(stdout); return; }
  if(d>=J) return;
  if(SCAP>=0 && cmp(x,&CAP)>0) return; // value cap: x > 2^SCAP * U
  int r=mod3(x); if(r==0) return;
  big c;
  if(r==2){ oddback(x,&c); rec(&c,d+1,e); }
  if(e<E0){ dbl(x,&c); rec(&c,d+1,e+1); }
}
static void parse(const char*s,big*b){ memset(b,0,sizeof *b); int n=strlen(s); while(n&&(s[n-1]=='\n'))n--; for(int i=0;i<n;i++){ char ch=s[n-1-i]; int v=ch<='9'?ch-'0':ch-'a'+10; b->l[i/8]|=(uint32_t)v<<(4*(i%8)); } }
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"); char buf[1024]; big U; fgets(buf,1024,f); parse(buf,&U); fgets(buf,1024,f); parse(buf,&Y);
  J=atoi(argv[2]); E0=atoi(argv[3]); if(argc>4){ SCAP=atoi(argv[4]); CAP=U; for(int i=0;i<SCAP;i++){ big t; dbl(&CAP,&t); CAP=t; } } rec(&U,0,0);
  printf("SCAP %d ",SCAP); printf("J %d E0 %d nodes %llu found %llu maxdepth %llu\n",J,E0,nodes,found,maxdepth);
  printf("nodes by evens:"); for(int e=0;e<=E0 && e<4096;e+=8) printf(" %d:%llu",e,hist[e]); printf("\n"); return 0; }
