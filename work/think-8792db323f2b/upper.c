// For every B = 10 mod 144 in [lo,hi], B >= 196609: does an arm x in {B, 9B-1} leave [0,B^2]
// before visiting the wallet [1, B/196609]?  (Exactly: bandPair B = false, given the orbit terminates here.)
// Prints each such B with which arm, exit clock.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int arm(u128 x,u128 M,u128 w,int*clk){ int c=0; for(;;){ if(x>M){*clk=c;return 1;} if(x<=w) return 0; x=(x&1)?(3*x+1)/2:x/2; c++; if(c>100000){*clk=-1;return 2;} } }
int main(int argc,char**argv){
  uint64_t lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  uint64_t B=lo+((10+144-lo%144)%144); unsigned long cnt=0;
  for(;B<=hi;B+=144){ u128 M=(u128)B*B, w=B/196609; int c1=0,c2=0;
    int a=arm(B,M,w,&c1), b=arm((u128)9*B-1,M,w,&c2);
    if(a||b){cnt++; printf("B=%llu lower=%d(clock %d) upper=%d(clock %d)\n",(unsigned long long)B,a,c1,b,c2);} }
  printf("range [%llu,%llu]: unpaid-band parents in class 10 mod 144: %lu\n",(unsigned long long)lo,(unsigned long long)hi,cnt);
}
