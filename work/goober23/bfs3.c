// bidirectional closure search over nodes (a,e); own-one helper gates only (grade<=2), see search.py
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef unsigned __int128 u128;
typedef struct { u128 a; u128 x0; int32_t par; uint8_t e, i, bw, deg, side; } Node;
static int GR[729];
static Node *nodes; static long nn=0, NMAX;
static int32_t *ht; static long HS;
static u128 P3[80];
static u128 BC=472978, BS=419904;
static int JMIN=30; static int IMAX, EMAX, ESTORE, DEGMAX=2, CD=3;
static long found=-1, foundother=-1;
static inline uint64_t hsh(u128 a,int e,int side){ uint64_t h=(uint64_t)a*0x9E3779B97F4A7C15ULL ^ (uint64_t)(a>>64)*0xC2B2AE3D27D4EB4FULL ^ (uint64_t)e*0x165667B19E3779F9ULL; h^=h>>29; return h; }
static long lookup(u128 a,int e,int side){ // returns idx or -1
  uint64_t h=hsh(a,e,side)%HS;
  for(;;){ int32_t v=ht[h]; if(v<0) return -1; if(nodes[v].a==a&&nodes[v].e==e&&nodes[v].side==side) return v; if(++h==HS) h=0; }
}
static void insert(long idx){ uint64_t h=hsh(nodes[idx].a,nodes[idx].e,nodes[idx].side)%HS; while(ht[h]>=0){ if(++h==HS) h=0;} ht[h]=idx; }
// queues by e
#define EB 128
static int32_t *q[2][EB]; static long qn[2][EB], qc[2][EB], qh[2][EB];
static void push(int s,int e,long idx){ if(qn[s][e]==qc[s][e]){ qc[s][e]=qc[s][e]?qc[s][e]*2:1024; q[s][e]=realloc(q[s][e],qc[s][e]*sizeof(int32_t)); } q[s][e][qn[s][e]++]=idx; }
static int gate_deg(u128 x0,int i,int m3){ // x form x0+2^i 3^m3 t ; returns deg or -1
  u128 q0=(x0-107)/729; int deg;
  if(m3>=12) deg=GR[(int)(q0%729)];
  else { int n=1; for(int k=0;k<12-m3;k++) n*=3; long step=1; for(int k=0;k<i;k++) step=step*2%729; for(int k=0;k<m3-6;k++) step=step*3%729;
    long qq=(long)(q0%729); deg=0; for(int t=0;t<n;t++){ int d=GR[(qq+step*t)%729]; if(d>deg){deg=d; if(deg>DEGMAX) return -1;} } }
  if(deg>DEGMAX) return -1;
  int sh=32*(CD-deg);
  u128 c=82+576*q0;
  if(!(c < (BC<<sh))) return -1;
  // slope 2^(i+6) 3^(m3-4) <= BS<<sh
  if(i+6>=100) return -1;
  u128 s=((u128)1<<(i+6)); if(m3-4>=40) return -1; 
  if(s > (BS<<sh)/P3[m3-4]) return -1;
  return deg;
}
static int fwd(u128 x,int i,u128 *out){ int o=0; for(int k=0;k<i;k++){ if(x&1){ if(x>>125) return -1; x=(3*x+1)>>1; o++; } else x>>=1; } *out=x; return o; }
static int sixok(u128 y,int i,int m){ // c=946+4608(y-50)/243, slope 2^(i+9) 3^(m-3); need 2^94 c < 2^(96+32CD) BC etc
  int sh=2+32*CD; if(sh>100) return 1;
  u128 c=946+4608*((y-50)/243);
  if(sh<=40){ if(!(c < (BC<<sh))) return 0; if(i+9>=100) return 0; u128 s=((u128)1<<(i+9)); if(s > (BS<<sh)/P3[m-3]) return 0; }
  return 1; }
static long curpar; static int curside, cure, curI;
static void emit(u128 a2,int e2,u128 x0,int i,int bw,int deg){
  if(e2>ESTORE||e2<0) return;
  if(lookup(a2,e2,curside)>=0) return;
  if(nn>=NMAX) return;
  Node *n=&nodes[nn]; n->a=a2; n->e=e2; n->x0=x0; n->i=i; n->bw=bw; n->deg=deg; n->par=curpar; n->side=curside;
  insert(nn);
  long o=lookup(a2,e2,1-curside);
  if(o>=0 && found<0){ found=nn; foundother=o; }
  if(e2<=EMAX) push(curside,e2,nn);
  nn++;
}
static u128 XB;
static void dfs(u128 x,int i,int o){
  int m=cure-o;
  if(m>=6){
    if(x%729==107){ int d=gate_deg(x,i,m); if(d>=0){ u128 ya; int yo=fwd(9*x-28,i,&ya); if(yo>=0) emit(ya,m+2+yo,x,i,0,d);} }
    if(m>=8 && x%6561==935){ u128 x0=(x+28)/9; int d=gate_deg(x0,i,m-2); if(d>=0){ u128 ya; int yo=fwd(x0,i,&ya); if(yo>=0) emit(ya,m-2+yo,x0,i,1,d);} }
  }
  if(m>=5 && i+9>=JMIN){
    if(x%243==50 && sixok(x,i,m)){ u128 ya; int yo=fwd(9*x-1,i,&ya); if(yo>=0) emit(ya,m+2+yo,x,i,0,0); }
    if(m>=7 && x%2187==449){ u128 y=(x+1)/9; if(sixok(y,i,m-2)){ u128 ya; int yo=fwd(y,i,&ya); if(yo>=0) emit(ya,m-2+yo,y,i,1,0);} }
  }
  if(i<curI && x<XB){
    dfs(2*x,i+1,o);
    if(x%3==2 && m>=6) dfs((2*x-1)/3,i+1,o+1);
  }
}
static void pr(u128 v){ char b[50]; int k=49; b[k]=0; if(!v) b[--k]='0'; while(v){ b[--k]='0'+(int)(v%10); v/=10;} printf("%s",b+k); }
static void chain(long idx){ while(nodes[idx].par>=0){ Node *n=&nodes[idx]; printf("G side=%d x0=",n->side); pr(n->x0); printf(" i=%d bw=%d deg=%d from=",n->i,n->bw,n->deg); pr(nodes[n->par].a); printf(",%d to=",nodes[n->par].e); pr(n->a); printf(",%d\n",n->e); idx=n->par; } }
int main(int argc,char**argv){
  IMAX=atoi(argv[1]); EMAX=atoi(argv[2]); ESTORE=atoi(argv[3]); NMAX=atol(argv[4]); double budget=atof(argv[5]);
  u128 a0=strtoull(argv[6],0,10); int e0=atoi(argv[7]); u128 a1=strtoull(argv[8],0,10); int e1=atoi(argv[9]);
  BC=strtoull(argv[10],0,10); BS=strtoull(argv[11],0,10); int callerdeg=atoi(argv[12]); DEGMAX=callerdeg; CD=callerdeg; if(argc>13) JMIN=atoi(argv[13]);
  // generalize size: sh=32*(callerdeg-deg)
  FILE*f=fopen("grades.txt","r"); for(int k=0;k<729;k++) fscanf(f,"%d",&GR[k]); fclose(f);
  P3[0]=1; for(int k=1;k<80;k++) P3[k]=P3[k-1]*3;
  XB=(u128)1<<84;
  nodes=malloc(NMAX*sizeof(Node)); HS=NMAX*2+1; ht=malloc(HS*sizeof(int32_t)); memset(ht,0xff,HS*sizeof(int32_t));
  nodes[0]=(Node){a0,0,-1,e0,0,0,0,0}; insert(0); push(0,e0,0);
  nodes[1]=(Node){a1,0,-1,e1,0,0,0,1}; insert(1); push(1,e1,1); nn=2;
  time_t t0=time(0); long nexp=0;
  while(found<0 && nn<NMAX && time(0)-t0<budget){
    int any=0;
    for(int s=0;s<2&&found<0;s++){
      int e; for(e=0;e<EB;e++) if(qh[s][e]<qn[s][e]) break;
      if(e==EB) continue; any=1;
      long idx=q[s][e][qh[s][e]++]; curpar=idx; curside=s; cure=e;
      curI = e<=13?IMAX: IMAX-8*(e-13); if(curI<30) curI=30; dfs(nodes[idx].a,0,0); nexp++;
      if(nexp%2000==0){ fprintf(stderr,"exp %ld nodes %ld side %d e %d t %ld\n",nexp,nn,s,e,(long)(time(0)-t0)); }
    }
    if(!any) break;
  }
  long cnt[2][EB]; memset(cnt,0,sizeof cnt); for(long k=0;k<nn;k++) cnt[nodes[k].side][nodes[k].e]++;
  printf("exp %ld nodes %ld\n",nexp,nn);
  for(int e=0;e<EB;e++) if(cnt[0][e]||cnt[1][e]) printf("e=%d  %ld %ld  (expanded %ld/%ld %ld/%ld)\n",e,cnt[0][e],cnt[1][e],qh[0][e],qn[0][e],qh[1][e],qn[1][e]);
  { double mn[2][EB],mx[2][EB]; for(int s=0;s<2;s++)for(int e=0;e<EB;e++){mn[s][e]=1e300;mx[s][e]=-1e300;}
    double a0d=(double)nodes[0].a; int e0=nodes[0].e;
    for(long k=0;k<nn;k++){ double eps=(double)nodes[k].a; for(int j=e0;j<nodes[k].e;j++) eps/=3.0; for(int j=nodes[k].e;j<e0;j++) eps*=3.0; eps-=a0d; int s=nodes[k].side,e=nodes[k].e; if(eps<mn[s][e])mn[s][e]=eps; if(eps>mx[s][e])mx[s][e]=eps; }
    for(int e=0;e<EB;e++) if((cnt[0][e]||cnt[1][e])&&e>=15) printf("eps e=%d  [%.3f,%.3f] [%.3f,%.3f]\n",e,mn[0][e],mx[0][e],mn[1][e],mx[1][e]); }
  if(found>=0){ printf("FOUND\n"); chain(found); printf("--\n"); chain(foundother); }
  return 0;
}
