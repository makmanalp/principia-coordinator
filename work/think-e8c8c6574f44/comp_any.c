// Size-bounded connected component, unsplit Low grammar on forms a + 2^p 3^q j (all j>=0).
// usage: comp aS pS qS aT pT qT L2max [log2 table size]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64; typedef unsigned __int128 u128; typedef __int128 i128;
static u64 *tab; static u64 mask; static u64 *Q; static uint32_t *par; static char *let; static u64 n=0, cap;
static inline u64 pack(u64 a,int p,int q){ return (a<<14)|((u64)p<<7)|(u64)q; }
static int lowp(u64 a,int p,int q){ if(a%144!=10||p<4||q<2) return 0; u64 f0=(27*a+2)>>4; if(f0&1) return p>=5; return (f0%8==4)&&p>=7; }
static int ins(u64 k){ u64 h=(k*0x9E3779B97F4A7C15ULL)>>20 & mask; while(tab[h]){ if(tab[h]==k) return 0; h=(h+1)&mask;} tab[h]=k; return 1; }
int main(int c,char**v){
  u64 aS=strtoull(v[1],0,10); int pS=atoi(v[2]),qS=atoi(v[3]); u64 aT=strtoull(v[4],0,10); int pT=atoi(v[5]),qT=atoi(v[6]);
  double L2=atof(v[7]); int lg=c>8?atoi(v[8]):28; mask=((u64)1<<lg)-1; cap=(u64)(0.62*(mask+1));
  tab=calloc(mask+1,8); Q=malloc(cap*8); par=malloc(cap*4); let=malloc(cap);
  if(!tab||!Q||!par||!let){puts("alloc");return 1;}
  double l3=log2(3.0); u128 bT=((u128)1<<pT); for(int i=0;i<qT;i++) bT*=3;
  u128 pw3[64]; pw3[0]=1; for(int i=1;i<64;i++) pw3[i]=pw3[i-1]*3;
  u64 neg=0,zero=0; long found=-1;
  ins(pack(aS,pS,qS)); Q[n]=pack(aS,pS,qS); par[n]=0xffffffff; let[n]='S'; n++;
  for(u64 i=0;i<n && found<0;i++){
    u64 k=Q[i]; u64 a=k>>14; int p=(k>>7)&127, q=k&127;
    u64 na[6]; int np[6],nq[6]; char nl[6]; int m=0;
    if(p>=1){ if(a&1){na[m]=3*a+1;np[m]=p;nq[m]=q+1;nl[m++]='o';} else {na[m]=a>>1;np[m]=p-1;nq[m]=q;nl[m++]='h';}
      if(q>=1&&a%3==1&&(((a-1)/3)&1)){na[m]=(a-1)/3;np[m]=p;nq[m]=q-1;nl[m++]='r';} }
    na[m]=2*a;np[m]=p+1;nq[m]=q;nl[m++]='d';
    if(lowp(a,p,q)){na[m]=9*a-1;np[m]=p;nq[m]=q+2;nl[m++]='g';}
    if(q>=4&&a%1296==89&&lowp((a+1)/9,p,q-2)){na[m]=(a+1)/9;np[m]=p;nq[m]=q-2;nl[m++]='G';}
    for(int j=0;j<m;j++){
      if(np[j]+nq[j]*l3>L2||na[j]>>49) continue;
      u64 kk=pack(na[j],np[j],nq[j]); if(!ins(kk)) continue;
      if(n>=cap){printf("FULL at %llu states (queue pos %llu)\n",n,i);return 2;}
      Q[n]=kk;par[n]=(uint32_t)i;let[n]=nl[j];
      i128 num=(i128)((u128)na[j]*bT)-(i128)(((u128)1<<np[j])*pw3[nq[j]]*aT);
      if(num<0) neg++; if(num==0){ zero++; if(nq[j]==qT||getenv("ANYAXIS")){found=n;} else if(zero<=3) printf("  axis node, other 3-power: a=%llu p=%d q=%d\n",na[j],np[j],nq[j]); }
      n++; if(found>=0) break;
    }
  }
  if(found<0){ printf("none L2max=%g states=%llu neg=%llu axis_other=%llu\n",L2,n,neg,zero); return 0; }
  // word
  static char w[100000]; int len=0; u64 x=found; while(par[x]!=0xffffffff){ w[len++]=let[x]; x=par[x]; }
  printf("FOUND L2max=%g states=%llu a=%llu p=%d q=%d len=%d\n",L2,n,Q[found]>>14,(int)((Q[found]>>7)&127),(int)(Q[found]&127),len);
  for(int i=len-1;i>=0;i--) putchar(w[i]); putchar('\n'); return 0;
}
