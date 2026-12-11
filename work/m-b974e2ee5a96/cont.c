// continue the exact enumeration from depth D0 to D1 by DFS (no state merging), __int128 exact.
#include <stdio.h>
#include <stdlib.h>
typedef __int128 I;
static I P3[80]; static int D0, D1; static unsigned long long acc[64];
static I rd(const char*s){int neg=0; if(*s=='-'){neg=1;s++;} I v=0; while(*s>='0'&&*s<='9'){v=v*10+(*s-'0');s++;} return neg?-v:v;}
static void dfs(int k, I m, int d, unsigned long long w){
  if(d==D1) return;
  for(int e=0;e<2;e++){
    int j = k<0?-k:0; int f = e ^ (int)(m&1); int k2=k+f-e; int j2=k2<0?-k2:0;
    I num = (f?3*m:m)*P3[j2]; num/=P3[j]; if(f) num+=P3[j2]; if(e) num-=P3[k2+j2];
    I m2 = num/2;
    if(k2==0 && m2==0){ acc[d+1]+=w>>1; continue; }
    dfs(k2,m2,d+1,w>>1);
  }
}
int main(int c,char**v){ D0=atoi(v[2]); D1=atoi(v[3]); P3[0]=1; for(int i=1;i<80;i++)P3[i]=P3[i-1]*3;
  FILE*f=fopen(v[1],"r"); long n; char mb[200], pb[200]; int k; fscanf(f,"%ld %s",&n,pb); unsigned long long mg0=strtoull(pb,0,10);
  // weights: mass p is scaled 2^D0; rescale to 2^D1
  for(long i=0;i<n;i++){ fscanf(f,"%d %s %s",&k,mb,pb); unsigned long long p=strtoull(pb,0,10); dfs(k,rd(mb),D0,p<<(D1-D0)); }
  unsigned long long tot=mg0<<(D1-D0); for(int d=D0+1;d<=D1;d++){ tot+=acc[d]; printf("p=%d merged=%llu/2^%d = %.6f\n",d,tot,D1,(double)tot/(double)(1ULL<<D1)); }
  return 0; }
