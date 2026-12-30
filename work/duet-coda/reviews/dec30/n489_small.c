#include <stdio.h>
#include <stdint.h>
int main(void){ uint64_t mx=0; int fail=0; uint64_t D0=207360;
 for (uint64_t x=2;x<=D0;x++){ unsigned __int128 z=x; int s=0;
   while (z>=x){ z=(z&1)?(3*z+1)/2:z/2; s++; if (z>mx) mx=(uint64_t)z; if (s>1000){fail++;break;} } }
 printf("starts 2..%llu: failures %d, largest value seen %llu\n",(unsigned long long)D0,fail,(unsigned long long)mx); return 0; }
