// own replay of the weight recipe: ./iter d rho1e4 steps tablefile outbin
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define G 65536ULL
#define K 100000000ULL
int main(int argc,char**argv){
  int d=atoi(argv[1]); long long rho=atoll(argv[2]); int steps=atoi(argv[3]);
  FILE*f=fopen(argv[4],"r"); uint64_t ca[19]; static uint64_t T[65537], Q[2*65536+1];
  for(int a=1;a<=18;a++) fscanf(f,"%llu",&ca[a]);
  for(int i=0;i<=65536;i++) fscanf(f,"%llu",&T[i]);
  for(int i=0;i<=2*65536;i++) fscanf(f,"%llu",&Q[i]);
  fclose(f);
  uint64_t M=1; for(int i=0;i<d;i++) M*=3; uint64_t M3=3*M;
  uint64_t *w=malloc(M*8), *v=malloc(M*8);
  // edges: for each lift z (mod 3M) the 6 children (mod M) and coefficients
  uint32_t *ch=malloc(M3*6*4); uint8_t *ea=malloc(M3*6);
  for(uint64_t z=0;z<M3;z++){ if(z%3==0) continue; int n=0; uint64_t x=z;
    for(int a=1;a<=18;a++){ x=(2*x)%M3; int r=x%9; if(r==4||r==7){ ch[z*6+n]=(uint32_t)(((x-1)/3)%M); ea[z*6+n]=a; n++; } }
    if(n!=6){ printf("bad n\n"); return 1; } }
  for(uint64_t j=0;j<M;j++) w[j]=1000000;
  long long mingap=0; uint64_t minj=0;
  for(int it=0;it<=steps;it++){
    for(uint64_t j=0;j<M;j++){ if(j%3==0) continue;
      uint64_t bz[3], b=~0ULL;
      for(int l=0;l<3;l++){ uint64_t z=j+l*M, s=0; for(int n=0;n<6;n++) s+=ca[ea[z*6+n]]*w[ch[z*6+n]]; bz[l]=s/K; if(bz[l]<b) b=bz[l]; }
      uint64_t m=0; for(int l=0;l<3;l++){ unsigned __int128 num=(unsigned __int128)G*b; uint64_t i=(uint64_t)((num+bz[l]-1)/bz[l]); m+=T[i]; }
      uint64_t q=Q[m-G]; v[j]=(uint64_t)(((unsigned __int128)b*q)/G);
    }
    if(it==steps){ int first=1; uint64_t mn=~0ULL,mx=0;
      for(uint64_t j=0;j<M;j++){ if(j%3==0) continue; long long g=10000LL*(long long)v[j]-rho*(long long)w[j]; if(first||g<mingap){mingap=g;minj=j;first=0;} if(w[j]<mn)mn=w[j]; if(w[j]>mx)mx=w[j]; }
      printf("d=%d minw=%llu maxw=%llu mingap=%lld minj=%llu\n",d,mn,mx,mingap,minj);
      FILE*o=fopen(argv[5],"wb"); for(uint64_t j=0;j<M;j++){ if(j%3==0) continue; int64_t x=(int64_t)w[j]; fwrite(&x,8,1,o);} fclose(o);
    } else { uint64_t*t=w; w=v; v=t; }
  }
  return 0; }
