// worlds.c (Dingus110): directed transfer P(x) => P(3x) on x = R mod M in other worlds.
// T(n) = n/2 or (A n + D)/2.  P(n) = the orbit of n enters the cycle that the orbit of 1 enters.
// usage: worlds A D M R N      (5x+1: cap 4000 steps or |n| > 2^110 counted as not-P)
#include <stdio.h>
#include <stdlib.h>
typedef __int128 I;
static int A, D;
static I cyc1min;
static I absI(I x){ return x < 0 ? -x : x; }
static I step(I n){ return (n & 1) ? (A*n + D)/2 : n/2; }
// returns min of the cycle entered (Brent-free: Floyd), or 0 if cap/overflow
static I fate(I n){
  I slow = n, fast = n; int c = 0;
  for (;;){
    slow = step(slow); fast = step(step(fast)); c++;
    if (absI(fast) > ((I)1 << 110) || c > 4000) return 0;
    if (slow == fast) break;
  }
  I m = slow, z = step(slow); while (z != slow){ if (absI(z) < absI(m)) m = z; z = step(z); }
  return m;
}
int main(int argc, char **argv){
  A = atoi(argv[1]); D = atoi(argv[2]); long M = atol(argv[3]), R = atol(argv[4]), N = atol(argv[5]);
  cyc1min = fate(1);
  long tot = 0, pa = 0, pb = 0, up = 0, down = 0;
  for (long x = R; x <= N; x += M){
    if (x <= 0) continue;
    int a = (fate(x) == cyc1min && cyc1min != 0), b = (fate(3*(I)x) == cyc1min && cyc1min != 0);
    tot++; pa += a; pb += b; up += (a && !b); down += (!a && b);
  }
  printf("world %dx%+d  x=%ld mod %ld, x<=%ld: n=%ld  P(x) %.4f  P(3x) %.4f  up-fail [P(x),notP(3x)] %ld (%.4f)  down-fail %ld (%.4f)  cycle-of-1 min %lld\n",
    A, D, R, M, N, tot, (double)pa/tot, (double)pb/tot, up, (double)up/tot, down, (double)down/tot, (long long)cyc1min);
  return 0;
}
