/* World control for n-4288a9e6f3: in the 3x+d world T_d(n)=n/2 or (3n+d)/2, count
   E_d(N)  = #{1<=t<=N : [27t+d reaches the trivial cycle] != [54t+d reaches the trivial cycle]}   (binary label)
   D_d(N)  = #{1<=t<=N : cycle(27t+d) != cycle(54t+d)}                                            (cycle label)
   trivial cycle = the one through |d| ({d,2d} for d>0, fixed point |d| for d<0). Own code, exact 64-bit integers
   (overflow guarded). Usage: world_E d K   -> prints N=2^k for k=10,12,..,K. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef int64_t i64;
static i64 d;
static inline i64 T(i64 n){ if(n&1){ if(n>(INT64_MAX/4)||n<-(INT64_MAX/4)){fprintf(stderr,"overflow\n");exit(2);} return (3*n+d)/2; } return n/2; }
static i64 cycmin(i64 v){ /* v is assumed to enter a cycle: burn in, then take the min over the cycle */
  for(int i=0;i<200000;i++) v=T(v);
  i64 s=v,m=v; long c=0; do{ v=T(v); if(v<m)m=v; if(++c>100000000L){fprintf(stderr,"no cycle found\n");exit(3);} }while(v!=s); return m; }
int main(int argc,char**argv){
  d=atoll(argv[1]); int K=atoi(argv[2]); i64 NM=54*((i64)1<<K)+64;
  i64 *lab=malloc(sizeof(i64)*NM); if(!lab) return 1;
  for(i64 n=1;n<NM;n++){
    i64 v=n; long steps=0; i64 res=0; int done=0;
    while(!done){
      v=T(v); steps++;
      if(v>0 && v<n){ res=lab[v]; done=1; }
      else if(v==n){ res=cycmin(n); done=1; }       /* n is on a cycle */
      else if(v<=0){ res=cycmin(v); done=1; }       /* left the positive integers (only possible for d<0) */
      else if(steps>3000){ /* no descent below n: Floyd cycle detection from here (a cycle whose minimum exceeds n) */
        i64 a=v,b=T(v); long c=0; while(a!=b){ a=T(a); b=T(T(b)); if(++c>50000000L){ fprintf(stderr,"d=%lld n=%lld: no cycle and no descent\n",(long long)d,(long long)n); exit(4);} }
        res=cycmin(a); done=1; } }
    lab[n]=res; }
  i64 triv = d>0? d : -d; if(lab[triv]!=cycmin(triv)){fprintf(stderr,"bad trivial\n");return 5;}
  i64 tl=lab[triv];
  /* distinct cycle labels among the pair members */
  i64 seen[256]; int ns=0; i64 E=0,D=0; i64 t=1;
  for(int k=10;k<=K;k+=2){
    i64 N=(i64)1<<k;
    for(;t<=N;t++){ i64 a=lab[27*t+d], b=lab[54*t+d];
      if(a!=b)D++; if((a==tl)!=(b==tl))E++;
      for(int w=0;w<2;w++){ i64 x=w?b:a; int f=0; for(int i=0;i<ns;i++) if(seen[i]==x){f=1;break;} if(!f&&ns<256)seen[ns++]=x; } }
    printf("d=%lld k=%d N=%lld cycles_seen=%d E=%lld D=%lld E/N=%.5f D/N=%.5f D*sqrt(k)/N=%.4f\n",(long long)d,k,(long long)N,ns,(long long)E,(long long)D,(double)E/N,(double)D/N,(double)D*__builtin_sqrt((double)k)/N);
  }
  return 0; }
