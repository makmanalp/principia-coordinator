/* Enumerate crossed equal-clock cells: residues c mod 2^j (j<=J) with
   T^j c = 9*T^j(9c-1) - 1 identically on the cylinder (T = shortcut map).
   State at depth i for cylinder c = cr + 2^i t:
     T^i(c)      = U + 3^a  t
     T^i(9c-1)   = V + 9*3^ap t
   Identity at depth j iff a == ap+4 and U == 9V-1.
   lam = 9*2^j/3^a; with LAMPRUNE=1 we keep only branches that can still reach 3^a > 9*2^j.
   Output lines: j a ap cr U V   (int128 printed via two 64-bit halves if needed). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 i128;
static int J, LAMPRUNE, USEONLY=0, MMAX=99;
static long long cheapjm[64][64], usejm[64][64];
static double L3, L2;
static long long count = 0, nodes = 0, cntj[64];
static i128 p3[80];
static void pr(i128 x){ if(x<0){putchar('-'); x=-x;} char b[64]; int n=0; do{ b[n++]='0'+(int)(x%10); x/=10;}while(x); while(n) putchar(b[--n]); }
static void dfs(int i, long long cr, i128 U, int a, i128 V, int ap){
  nodes++;
  if(i>0 && a==ap+4 && U==9*V-1){
    int cheap = (a*L3 > log(9.0)+i*L2);
    if(!LAMPRUNE || cheap){ count++; cntj[i]++;
      int usable = (int)(((V%9)+9)%9)==1;
      if(cheap){ cheapjm[i][a]++; if(usable) usejm[i][a]++;
        if((!USEONLY || usable) && a<=MMAX){ printf("%d %d %d %lld ", i, a, ap, cr); pr(U); putchar(' '); pr(V); putchar('\n'); } } }
  }
  if(i==J) return;
  if(LAMPRUNE && (a + (J-i))*L3 <= log(9.0)+J*L2) return;
  int dl = ap - a; /* need dl == -4 at the end */
  if(abs(dl+4) > J-i) return;
  for(int b=0;b<2;b++){
    i128 u = U + (b? p3[a]:0);
    i128 v = V + (b? 9*p3[ap]:0);
    i128 U2, V2; int a2=a, ap2=ap;
    if(u&1){ U2=(3*u+1)/2; a2++; } else U2=u/2;
    if(v&1){ V2=(3*v+1)/2; ap2++; } else V2=v/2;
    dfs(i+1, cr + (b? (1LL<<i):0), U2, a2, V2, ap2);
  }
}
int main(int argc, char**argv){
  J=atoi(argv[1]); LAMPRUNE=atoi(argv[2]); if(argc>3) USEONLY=atoi(argv[3]); if(argc>4) MMAX=atoi(argv[4]);
  L3=log(3.0); L2=log(2.0);
  p3[0]=1; for(int k=1;k<80;k++) p3[k]=3*p3[k-1];
  dfs(0, 0, 0, 0, -1, 0);
  fprintf(stderr,"J=%d lamprune=%d solutions=%lld nodes=%lld\n",J,LAMPRUNE,count,nodes);
  for(int j=1;j<=J;j++) if(cntj[j]) fprintf(stderr,"  j=%d: %lld\n", j, cntj[j]);
  double S=0; for(int j=1;j<=J;j++) for(int m=0;m<64;m++) if(cheapjm[j][m]){ fprintf(stderr,"jm %d %d cheap %lld usable %lld\n", j,m,cheapjm[j][m],usejm[j][m]); S+=usejm[j][m]*9.0*pow(3.0,-m);} 
  fprintf(stderr,"unionbound_usable %.6e\n", S);
  return 0;
}
