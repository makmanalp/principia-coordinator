#include <stdio.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  int qmax=28; if(argc>1) sscanf(argv[1],"%d",&qmax);
  for(int q=1;q<=qmax;q++){
    uint64_t M=1ULL<<q; long nA=0,nB=0;
    for(uint64_t r=0;r<M;r++){
      u128 x=(u128)r+M, xp=81*x-10; int o=0,op=0;
      u128 v=x,w=xp;
      for(int i=0;i<q;i++){ if(v&1){v=(3*v+1)>>1;o++;} else v>>=1; if(w&1){w=(3*w+1)>>1;op++;} else w>>=1; }
      if(o==op && w==81*v-10){ nA++; printf("A q=%d r=%llu o=%d grow=%d y27=%d\n",q,(unsigned long long)r,o,(int)0,(int)0);}
      if(v==81*w-10){ nB++; printf("B q=%d r=%llu o=%d op=%d\n",q,(unsigned long long)r,o,op);}
    }
    fprintf(stderr,"q=%d A=%ld B=%ld\n",q,nA,nB);
  }
}
