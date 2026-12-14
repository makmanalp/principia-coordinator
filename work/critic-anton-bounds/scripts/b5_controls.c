// Controls for note n-aae3c232f0. Dingus52.
// (1) world 3x+5, label "reaches 1": label changes at offsets 1, 3, 5, 25 (offset 5 is the conjugate of the adjacent
//     pair of world 1; offset 1 corresponds to offset 1/5 in world 1, where no counted merger exists).
//     world 1, label "visits 5": offsets 1, 5.  Printed: changes/X.
// (2) counted mergers of (n,n+a) in world 3x+5 by time 40: share of n<2^20 merged, a=1,3,5,25.
// (3) planted map T'' (T except 3^j -> 3^(j+1), j>=J=2): nonreachers are 2^k 3^j, j>=2. L2 bound on A(X)-1:
//     sqrt(sum_{n in S} 240 sigma3(n) exp(-2 pi n/X)) / X^1.5.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(){
  long M=(1L<<26)+64; unsigned char *b5=malloc(M+1), *w5=malloc(M+1);
  for(long n=0;n<=M;n++){ if(n<5){b5[n]=(n==3);continue;} if(n==5){b5[n]=1;continue;}
    unsigned long v=n; int lab; while(1){ v=(v&1)?(3*v+1)/2:v/2; if(v==5){lab=1;break;} if(v<(unsigned long)n){lab=b5[v];break;} } b5[n]=lab; }
  for(long n=0;n<=M;n++){ if(n==0){w5[n]=0;continue;} unsigned long v=n; int lab; 
    long st=0; while(1){ v=(v&1)?(3*v+5)/2:v/2; st++; if(v==(unsigned long)n){lab=(n==1||n==2||n==4);break;} if(v<(unsigned long)n){lab=w5[v];break;} if(st>100000){lab=0;break;} /* small n feeding a cycle above itself, e.g. 3 -> cycle of 19 */ } w5[n]=lab; }
  int offs[4]={1,3,5,25};
  printf("(1) label changes per X at offset a\n");
  for(int k=10;k<=26;k+=4){ long X=1L<<k; printf("  X=2^%d: world 3x+5:",k);
    for(int oi=0;oi<4;oi++){ long c=0; for(long n=1;n<X;n++) c+=(w5[n]!=w5[n+offs[oi]]); printf(" a=%d: %.4f",offs[oi],(double)c/X); }
    printf(" | world 1 visits-5:"); for(int oi=0;oi<3;oi+=2){ long c=0; for(long n=1;n<X;n++) c+=(b5[n]!=b5[n+offs[oi]]); printf(" a=%d: %.4f",offs[oi],(double)c/X); }
    printf("\n"); }
  printf("(2) world 3x+5: share of n in [1,2^20) with a counted merger of (n,n+a) by time 40\n ");
  for(int oi=0;oi<4;oi++){ long a=offs[oi], mg=0; for(long n=1;n<(1L<<20);n++){ unsigned long u=n,v=n+a; int h=0,ok=0;
      for(int i=0;i<40;i++){ if(u==v&&h==0){ok=1;break;} int pu=u&1,pv=v&1; u=pu?(3*u+5)/2:u/2; v=pv?(3*v+5)/2:v/2; h+=pu-pv; } mg+=ok; }
    printf(" a=%ld: %.4f",a,(double)mg/(1L<<20)); }
  printf("\n(3) planted map: sqrt(sum over n=2^k 3^j (j>=2) of 240 sigma3(n) exp(-2 pi n/X)) / X^1.5\n ");
  for(int xl=10;xl<=40;xl+=6){ double X=ldexp(1.0,xl), sum=0; 
    for(int j=2;j<60;j++){ double p3=pow(3.0,j); if(p3>60*X) break; for(int k=0;k<70;k++){ double n=p3*ldexp(1.0,k); if(n>60*X) break;
        // sigma3(2^k 3^j) = (8^(k+1)-1)/7 * (27^(j+1)-1)/26
        double s3=(pow(8.0,k+1)-1)/7*(pow(27.0,j+1)-1)/26; sum+=240*s3*exp(-2*M_PI*n/X); } }
    printf(" X=2^%d: %.4f",xl,sqrt(sum)/pow(X,1.5)); }
  printf("\n"); return 0;
}
