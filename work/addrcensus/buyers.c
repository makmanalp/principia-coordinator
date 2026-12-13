// buyers.c -- actual height-one buyers B = 82 + 576u on rows (2,1)-(2,4), B < LIMIT: exact entry clocks.
//   s_lo = least i with T^i(B) <= B/324,  s_hi = least i with T^i(9B-1) <= B/324   (interval of n-d24a9194de)
//   em   = least i <= max(s_lo,s_hi) with T^i(B) = T^i(9B-1) (equal-clock meeting), or -1
//   resid = Residual J at J = floor(log2) by the tests (U), (N) of WalletUnifiedResidual as transcribed in
//           work/vjmap/resid.py (ticket and literal progressions included)
//   run1 = longest run of consecutive odd steps of the upper arm before entry (shadow of the fixed point -1)
// Output: histogram of s_hi and s_lo per row and per bit-length; the TOP buyers by s_hi/log2(B); counts.
// Usage: buyers LOG2LIMIT TOPK OUTPREFIX
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
static inline u128 T(u128 n){ return (n&1) ? (3*n+1)>>1 : n>>1; }
static int check(int n, u128 x, u128 y){ for(int i=0;i<n;i++){ if(x==y) return 1; x=T(x); y=T(y);} return x==y; }
static int lg(uint64_t n){ return n ? 63-__builtin_clzll(n) : 0; }
static int ticket(uint64_t b){ // (19252, 39582418599936), others have modulus > 2^62 so only b == b0 matters
  return b%39582418599936ULL==19252 || b==9595 || b==12754; }
static int residual(uint64_t x){
  int J=lg(x);
  int markU = check(J,(u128)64*x,(u128)576*x-1) || ticket(x);
  if(markU && check(J,(u128)9*x-1,(u128)6561*x-1)) return 0;
  if(ticket(x)) return 0;
  if(x%288==82){ uint64_t u=(x-82)/288; u128 a=568+(u128)1944*u; int Ju=lg(u);
    int cheap = check(Ju,a,9*a-1) || a==327160;
    if(cheap && check(Ju,a-15,9*a-1)) return 0; }
  if(x==48466) return 0;
  return 1; }
typedef struct { double key; uint64_t B; int slo, shi, em, run1, row; } rec;
static int cmp(const void*a,const void*b){ double x=((rec*)a)->key,y=((rec*)b)->key; return x<y?1:x>y?-1:0; }
int main(int argc,char**argv){
  int L=atoi(argv[1]); int K=atoi(argv[2]); char fn[512];
  uint64_t lim=(uint64_t)1<<L; rec *top=malloc(sizeof(rec)*2*K); int nt=0; double thr=-1;
  static long hhi[5][400], hlo[5][400]; long cntrow[5]={0}, nres[5]={0}, nem[5]={0}, late[5]={0}, late2[5]={0}, nonres_noem=0;
  for(uint64_t u=0; 82+576*u<lim; u++){
    int row; if(!(u&1)) row=1; else if((u&3)==1) row=2; else if((u&7)==7) row=3; else if((u&15)==11) row=4; else continue;
    uint64_t B=82+576*u; u128 x=B, y=(u128)9*B-1; int slo=-1, shi=-1, em=-1, run=0, run1=0;
    for(int i=0;i<4000;i++){
      if(slo<0 && 324*x<=B) slo=i;
      if(shi<0 && 324*y<=B) shi=i;
      if(em<0 && x==y) em=i;
      if(slo>=0 && shi>=0) break;
      if(shi<0){ if(y&1){ run++; if(run>run1) run1=run; } else run=0; }
      x=T(x); y=T(y); }
    int r=residual(B); cntrow[row]++; nres[row]+=r; if(em>=0) nem[row]++; if(!r && em<0) nonres_noem++;
    int bl=lg(B); if(shi<0||slo<0){ fprintf(stderr,"no entry B=%llu\n",(unsigned long long)B); shi=slo=3999; }
    if(shi>bl-3) late[row]++; if(shi>2*bl) late2[row]++;
    hhi[row][shi<400?shi:399]++; hlo[row][slo<400?slo:399]++;
    double key=(double)shi/ (bl>0?bl:1);
    if(B>=(1u<<16) && key>thr){ top[nt].key=key; top[nt].B=B; top[nt].slo=slo; top[nt].shi=shi; top[nt].em=em; top[nt].run1=run1; top[nt].row=row; nt++;
      if(nt==2*K){ qsort(top,nt,sizeof(rec),cmp); nt=K; thr=top[K-1].key; } }
  }
  qsort(top,nt,sizeof(rec),cmp); if(nt>K) nt=K;
  snprintf(fn,512,"%s.summary.tsv",argv[3]); FILE*f=fopen(fn,"w");
  fprintf(f,"# row\tbuyers_below_2^%d\tResidual_log2\tequal_clock_meeting_before_entry\tupper_entry_clock>log2(B)-3\tupper_entry_clock>2*log2(B)\n",L);
  for(int r=1;r<=4;r++) fprintf(f,"(2,%d)\t%ld\t%ld\t%ld\t%ld\t%ld\n",r,cntrow[r],nres[r],nem[r],late[r],late2[r]);
  fprintf(f,"# non-Residual without equal-clock meeting before entry: %ld\n",nonres_noem); fclose(f);
  snprintf(fn,512,"%s.hist.tsv",argv[3]); f=fopen(fn,"w"); fprintf(f,"# clock\tupper(2,1)\tupper(2,2)\tupper(2,3)\tupper(2,4)\tlower(2,1)\tlower(2,2)\tlower(2,3)\tlower(2,4)\n");
  for(int i=0;i<400;i++){ long s=0; for(int r=1;r<=4;r++) s+=hhi[r][i]+hlo[r][i]; if(!s) continue; fprintf(f,"%d",i); for(int r=1;r<=4;r++) fprintf(f,"\t%ld",hhi[r][i]); for(int r=1;r<=4;r++) fprintf(f,"\t%ld",hlo[r][i]); fprintf(f,"\n"); } fclose(f);
  snprintf(fn,512,"%s.top.tsv",argv[3]); f=fopen(fn,"w"); fprintf(f,"# row\tB\tlower_entry_clock\tupper_entry_clock\tequal_clock_meeting\tlongest_odd_run_upper\tupper_clock/log2B\n");
  for(int i=0;i<nt;i++) fprintf(f,"(2,%d)\t%llu\t%d\t%d\t%d\t%d\t%.3f\n",top[i].row,(unsigned long long)top[i].B,top[i].slo,top[i].shi,top[i].em,top[i].run1,top[i].key); fclose(f);
  return 0; }
