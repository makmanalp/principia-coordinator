#include <stdio.h>
#include <stdint.h>
int main(void){ uint64_t worst=0, arg=0, n=0; int fail=0;
  for (uint64_t x=3; x < (1ULL<<26); x+=2){ unsigned __int128 z=x; uint64_t s=0;
    while (z >= x){ z = (z&1) ? (3*z+1)/2 : z/2; s++; if (s>100000){fail=1;break;} }
    if (s>worst){worst=s;arg=x;} n++; }
  printf("odd starts %llu, failures %d, longest %llu shortcut steps at %llu\n",(unsigned long long)n,fail,(unsigned long long)worst,(unsigned long long)arg); return 0; }
