// harmonic mass by projection depth for fibre(v0), odd x < 2^K
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  int K=atoi(argv[1]); int v0=atoi(argv[2]);
  uint64_t NM=((uint64_t)1<<K), half=NM/2+1;
  int32_t *M=malloc(4*half); uint64_t *P=malloc(8*half); int16_t *D=malloc(2*half);
  double H[300]={0}; long cnt[300]={0};
  uint64_t stk[4000]; int sa[4000];
  for(uint64_t x=3;x<NM;x+=2){
    int n=0; uint64_t y=x;
    while(1){ uint64_t z=3*y+1; int a=__builtin_ctzll(z); z>>=a; stk[n]=y; sa[n]=a; n++; if(z==1||z<x){y=z;break;} y=z; }
    int32_t Mz=0; uint64_t pz=0; int dz=0; int zone=(y==1);
    if(!zone){Mz=M[y>>1]; pz=P[y>>1]; dz=D[y>>1];}
    for(int i=n-1;i>=0;i--){ int32_t Mi; uint64_t pi; int di;
      if(zone){Mi=0;pi=stk[i];di=0;zone=0;}
      else{int32_t val=4*sa[i]-7+Mz; if(val>=0){Mi=val;pi=pz;di=dz+1;} else {Mi=0;pi=stk[i];di=0;}}
      Mz=Mi;pz=pi;dz=di; }
    M[x>>1]=Mz; P[x>>1]=pz; D[x>>1]=dz;
    if(pz==(uint64_t)v0){ H[dz]+=1.0/x; cnt[dz]++; }
  }
  for(int m=0;m<300;m++) if(cnt[m]) printf("%d %ld %.7f\n",m,cnt[m],H[m]);
  return 0;
}
