// Nodes of the predecessor tree of -1 (as N=|n|, map S(N)=(3N-1)/2 odd, N/2 even), first letter D.
// cnt[h] = number of backward words W1 = D...I valid on -1 with exactly h letters D (ending in I).
// usage: ./tree H
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef unsigned long long u64;
int H; std::vector<u64> cnt;
void dfs(u64 N, int h){
  // children
  if (N % 3 == 1){ u64 x = (2*N+1)/3; cnt[h]++; dfs(x, h); }
  if (h < H) dfs(2*N, h+1);
}
int main(int c, char**v){ H = atoi(v[1]); cnt.assign(H+1,0); dfs(2,1);
  for(int h=1;h<=H;h++) printf("%d %llu\n", h, cnt[h]); }
