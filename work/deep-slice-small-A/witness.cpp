// Kill test for predecessor covers of the deep slice D_A (E = A+2).
// Slice: m = 67 mod 243 and m = -1 mod 2^E.  T = shortcut map.
// A certificate line (class z = r mod 3^j, backward word W, end form m = p + q t) needs q <= 4.5K*3^j,
// so every member z of its class has a T-preimage m in the slice with 2m <= 9K(2z-1)+... ; we use the
// weaker necessary condition  2m <= 1769481 z  (9K = 1769481), and NO path condition.
// Sieve: for every slice m <= M follow the T-orbit to 1 and mark each z on it with z <= Z, 2m <= 1769481 z.
// Any unmarked z <= Z (3 does not divide z), with 1769481 z <= 2M, lies in no certificate class.
// usage: ./witness E Z [print] [mult]   (mult: budget multiplier, 2 => m <= 9K z)
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef unsigned long long u64; typedef unsigned __int128 u128;
int main(int c,char**v){
  int E=atoi(v[1]); u64 Z=atoll(v[2]); int pr=c>3?atoi(v[3]):20;
  u64 NK=1769481ULL*(c>4?atoll(v[4]):1); u64 M=(u64)(((u128)NK*Z)/2)+1;
  u64 mod=243ULL<<E, TR=0; for(u64 x=67;;x+=243) if((x+1)%(1ULL<<E)==0){TR=x;break;}
  std::vector<unsigned char> mark(Z+1,0); std::vector<unsigned int> cntz;
  u64 orbits=0, maxv=0;
  for(u64 m=TR;m<=M;m+=mod){ orbits++;
    u128 x=m; u128 lo=((u128)2*m+NK-1)/NK;       // z >= ceil(2m/NK)
    while(x!=1){ x=(x&1)?(3*x+1)/2:x/2; if(x<=Z && x>=lo){ if(mark[(u64)x]<255) mark[(u64)x]++; } if(x>maxv&& x<((u128)1<<64)) maxv=(u64)x; if(x>>100){fprintf(stderr,"overflow\n");return 1;} }
  }
  u64 n=0,w=0,first=0,nt=0,wt=0; u64 hist[6]={0,0,0,0,0,0};
  for(u64 z=4;z<=Z;z++){ if(z%3==0) continue; n++; int k=mark[z]; hist[k<5?k:5]++; if(z>Z/2){nt++; if(!k)wt++;} if(!k){ w++; if(!first)first=z; if((long long)w<=pr) printf("witness z=%llu\n",z);} }
  printf("NK=%llu ",NK); printf("E=%d A=%d slice m=%llu mod %llu, M=%llu orbits=%llu : z in [4,%llu], 3 !| z: %llu, with no slice preimage: %llu (%.6f), first %llu\n",E,E-2,TR,mod,M,orbits,Z,n,w,(double)w/n,first);
  printf("  top window (%llu,%llu]: %llu of %llu (%.3e)\n",Z/2,Z,wt,nt,(double)wt/nt);
  printf("  count histogram 0,1,2,3,4,>=5: %llu %llu %llu %llu %llu %llu\n",hist[0],hist[1],hist[2],hist[3],hist[4],hist[5]);
}
