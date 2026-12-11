// Backward relay search. Input lines: id xres r U F first maxdepth
//  xres = x mod 3^r (decimal), U = log2(x/n) (y<n iff H < -U), F = free ternary digit budget,
//  first: 0 = first backward step must be even pred (2x), 1 = must be odd pred, 2 = any.
// Emits: id word(backward, E/O) freeUsed   for every node y = 39 mod 576 that is the strict min of its path and < n.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static const double L3=1.5849625007211562, EPS=1e-9;
static u128 P3[80];
static char word[4096]; static const char *ID; static double TGT0; static int MAXD; static long long nodes, hits; static int PAID=0; static double FLOOR;
static u128 parse(const char*s){u128 v=0;while(*s){v=v*10+(*s-'0');s++;}return v;}
// z known mod 3^r (if r>0). k depth, H height, rmin = min height over earlier nodes, fr = free digits left
static void rec(u128 z,int r,int k,double H,double rmin,int fr,int fused){
  nodes++;
  double tgt = rmin < TGT0 ? rmin : TGT0;
  if(PAID){ if(H<FLOOR){ word[k]=0; printf("%s %s %d\n",ID,word,fused); hits++; return;} tgt=FLOOR; }
  // candidate y?
  if(!PAID && k>=6 && H < tgt-EPS && word[k-1]=='O'&&word[k-2]=='O'&&word[k-3]=='O'&&word[k-4]=='E'&&word[k-5]=='O'&&word[k-6]=='O'){
    int need = r>=2?0:2-r; int ok=1;
    if(r>=2){ if(z%9!=3) ok=0; } else if(r==1){ if(z%3!=0) ok=0; }
    if(ok && need<=fr){ word[k]=0; printf("%s %s %d\n",ID,word,fused+need); hits++; }
  }
  if(k>=MAXD) return;
  int budget = r+fr;   // max further odd steps (final ternary digits ignored: slightly weak prune)
  double nm = H<rmin?H:rmin;
  // even pred: 2z
  { double H2=H+1.0; if(H2-(L3-1.0)*budget < tgt){ word[k]='E'; rec(r>0?(2*z)%P3[r]:0,r,k+1,H2,nm,fr,fused);} }
  // odd pred
  { double H2=H+1.0-L3;
    if(r>0){ if(z%3==2){ word[k]='O'; rec(((2*z-1)/3)%P3[r-1],r-1,k+1,H2,nm,fr,fused);} }
    else if(fr>0){ word[k]='O'; rec(0,0,k+1,H2,nm,fr-1,fused+1); }
  }
}
int main(int argc,char**argv){ if(argc>1){PAID=1;} P3[0]=1; for(int i=1;i<80;i++)P3[i]=P3[i-1]*3;
  char id[64], xs[128]; int r,F,first,maxd; double U;
  while(scanf("%63s %127s %d %lf %d %d %d",id,xs,&r,&U,&F,&first,&maxd)==7){
    u128 x=parse(xs)%P3[r]; ID=id; TGT0=-U; FLOOR=-U-2.0-17.584969656; MAXD=maxd; nodes=0; hits=0;
    double tgt=TGT0<0?TGT0:0; if(PAID)tgt=FLOOR; int budget=r+F;
    if(first!=1){ if(1.0-(L3-1.0)*budget<tgt){ word[0]='E'; rec((2*x)%P3[r],r,1,1.0,0.0,F,0);} }
    if(first!=0){ if(r>0){ if(x%3==2){ word[0]='O'; rec(((2*x-1)/3)%P3[r-1],r-1,1,1.0-L3,0.0,F,0);} } else if(F>0){ word[0]='O'; rec(0,0,1,1.0-L3,0.0,F-1,1);} }
    fprintf(stderr,"%s nodes %lld hits %lld\n",id,nodes,hits);
  } return 0; }
