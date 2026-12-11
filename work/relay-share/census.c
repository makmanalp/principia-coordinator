// Exhaustive census of live row-0 sources n=4B-1=39+576a, n<2^LMAX (exact integers).
// Per bit length Lam=bits(n) (band L=Lam-3 of B): Z=#live; class counts for the relay classes of
// work/idea-scout/relay_classes.tsv (a mod 3^k); reserve-certified counts cert_R: 3^{o_{Lam-R}} >= 2^Lam.
// usage: census LMAX classes.tsv
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
#define MAXK 20
u64 *cls[MAXK]; int ncls[MAXK]; u64 p3[40];
int cmp(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
int inclass(u64 a,int *kk){for(int k=1;k<MAXK;k++) if(ncls[k]){u64 r=a%p3[k]; if(bsearch(&r,cls[k],ncls[k],8,cmp)){*kk=k;return 1;}} return 0;}
int main(int argc,char**argv){
  int LMAX=atoi(argv[1]); p3[0]=1; for(int i=1;i<40;i++)p3[i]=p3[i-1]*3;
  FILE*f=fopen(argv[2],"r"); char line[256]; fgets(line,256,f);
  for(int k=0;k<MAXK;k++){cls[k]=malloc(8*4000);ncls[k]=0;}
  int i_,k_; u64 a_; while(fscanf(f,"%d %llu %d %*s",&i_,&a_,&k_)==3){cls[k_][ncls[k_]++]=a_;}
  for(int k=0;k<MAXK;k++) qsort(cls[k],ncls[k],8,cmp);
  // omin[j]: least o with 3^o >= 2^j
  int omin[80]; {u128 t=1;int o=0; for(int j=0;j<80;j++){u128 pw=((u128)1)<<j; while(t<pw){t*=3;o++;} omin[j]=o;}}
  static u64 Z[64],C7[64],CA[64],cert[64][40],C7c[64],CAc[64],ck[64][MAXK],ckc[64][MAXK];
  int Rk[MAXK]; for(int k=1;k<MAXK;k++){int R=1; while((((u64)1)<<(R-1))<p3[k+2])R++; Rk[k]=R;}
  u64 hi=((u64)1)<<LMAX; int oc[80];
  for(u64 n=615;n<hi;n+=576){
    int Lam=64-__builtin_clzll(n); u128 x=n; int o=0,ok=1;
    for(int j=1;j<=Lam;j++){ if(x&1){x=(3*x+1)>>1;o++;} else x>>=1; if(x<n){ok=0;break;} oc[j]=o; }
    if(!ok)continue;
    Z[Lam]++; u64 a=(n-39)/576;
    for(int R=6;R<34&&R<Lam;R++) if(oc[Lam-R]>=omin[Lam]) cert[Lam][R]++;
    int k; if(inclass(a,&k)){CA[Lam]++; ck[Lam][k]++; int c=(Lam>Rk[k]&&oc[Lam-Rk[k]]>=omin[Lam]); CAc[Lam]+=c; ckc[Lam][k]+=c; if(a%2187==881){C7[Lam]++;C7c[Lam]+=c;}}
  }
  printf("R_k:"); for(int k=7;k<16;k++)printf(" k%d:%d",k,Rk[k]); printf("\n");
  for(int L=20;L<=LMAX;L++){
    printf("Lam %d Z %llu | k7class %llu (Z/2187=%.1f) cert %llu | allclasses %llu cert %llu | certR:",L,Z[L],C7[L],Z[L]/2187.0,C7c[L],CA[L],CAc[L]);
    for(int R=6;R<=24;R+=2)printf(" %d:%.4f",R,Z[L]?(double)cert[L][R]/Z[L]:0); printf(" 17:%.4f",Z[L]?(double)cert[L][17]/Z[L]:0);
    printf("\n   by k:"); for(int k=7;k<16;k++)printf(" %llu/%llu",ck[L][k],ckc[L][k]); printf("\n");
  }
}
