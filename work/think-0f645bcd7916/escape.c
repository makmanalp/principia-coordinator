// Exact-integer scan. For B = 10+144k, K<=B<=X, arms x in {B, 9B-1}: follow shortcut T inside band [1,B^2]
// until first wallet hit (0<y, K*y<=B) or until T(v) > B^2 (exit state e=v).
// Prints B, arm, exit step, exit state for every escaping arm.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
static void p128(u128 v){char b[50];int i=49;b[i]=0;if(!v)b[--i]='0';while(v){b[--i]='0'+(int)(v%10);v/=10;}fputs(b+i,stdout);}
int main(int argc,char**argv){u64 S0=strtoull(argv[1],0,10),X=strtoull(argv[2],0,10);const u64 K=argc>3?strtoull(argv[3],0,10):196609;
 u64 B0=10+144*(((S0>K?S0:K)-10+143)/144);
 for(u64 B=B0;B<=X;B+=144){u128 M=(u128)B*B;u64 w=B/K;
  for(int arm=0;arm<2;arm++){u128 v=arm?(u128)9*B-1:B;int j=0;
   while(1){ if(v<=w)break; u128 n=(v&1)?(3*v+1)/2:v/2; if(n>M){printf("ESC B=%llu arm=%d step=%d e=",B,arm,j);p128(v);printf("\n");fflush(stdout);break;} v=n;j++; if(j>100000){printf("LONG B=%llu arm=%d\n",B,arm);break;} }
  }}
 return 0;}
