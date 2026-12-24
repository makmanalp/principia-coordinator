/* Catalogue-free census of H2 pair merges (fast version of census.py; same definitions).
 * usage: census U0 U1 VSMALL
 * prints: "M u t kind v qa qb"  for every uniform merge with v >= u (candidates for affordable),
 *         "N u t kind v qa qb"  for every non-uniform pointwise coincidence,
 *         "S v umin t kind"     least donor u in [U0,U1) for each v < VSMALL (any price),
 *         "# ..."               totals.
 * 128-bit arithmetic; aborts if a value exceeds 2^125.
 */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static void pr(u128 x){ char s[64]; int n=0; if(!x){putchar('0');return;} while(x){s[n++]='0'+(int)(x%10); x/=10;} while(n--) putchar(s[n]); }
int main(int argc,char**argv){
  unsigned long long U0=strtoull(argv[1],0,10),U1=strtoull(argv[2],0,10); int VS=atoi(argv[3]);
  unsigned long long *smin=calloc(VS,sizeof*smin); int *st=calloc(VS,sizeof*st); char *sk=calloc(VS,1);
  unsigned long long merges=0,nonuni=0,steps=0,cand=0; const u128 LIM=((u128)1)<<125;
  for(unsigned long long u=U0;u<U1;u++){
    u128 a=665+(u128)729*u, b=9*a-10; int qa=0,qb=0,t=0;
    while(a>=665){
      if(a&1){a=(3*a+1)>>1;qa++;}else a>>=1;
      if(b&1){b=(3*b+1)>>1;qb++;}else b>>=1;
      t++;
      if(a>LIM||b>LIM){fprintf(stderr,"overflow at u=%llu\n",u);return 2;}
      int kind=0; u128 x=0;
      if(b==9*a-10 && a%729==665){kind=1;x=a;}
      else if(a==9*b-10 && b%729==665){kind=2;x=b;}
      if(kind){
        u128 v=(x-665)/729; merges++;
        int uni = kind==1 ? (qa==qb) : (qa==qb+4);
        if(!uni){nonuni++; printf("N %llu %d %s ",u,t,kind==1?"lower":"swapped"); pr(v); printf(" %d %d\n",qa,qb);}
        else if(v>=u){cand++; printf("M %llu %d %s ",u,t,kind==1?"lower":"swapped"); pr(v); printf(" %d %d\n",qa,qb);}
        if(v<(u128)VS){int i=(int)v; if(!sk[i]){sk[i]=kind;smin[i]=u;st[i]=t;}}
      }
    }
    steps+=t;
  }
  for(int i=0;i<VS;i++) if(sk[i]) printf("S %d %llu %d %s\n",i,smin[i],st[i],sk[i]==1?"lower":"swapped");
  printf("# donors [%llu,%llu) merges %llu nonuniform %llu candidates(v>=u) %llu steps %llu\n",U0,U1,merges,nonuni,cand,steps);
  return 0;
}
