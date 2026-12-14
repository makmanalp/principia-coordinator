// Note n-aae3c232f0, inputs of sections 3-4, exact on all residues mod 2^J (Haar measure of length-J cylinders).
// (A) U: P(tau_a > i) for the pair (x, x+a), tau = first time with equal state AND equal odd count; sqrt(i)*P.
// (B) a=1: E h_i^2 versus sum_{k<i} P(different parities at time k) (martingale identity) and sum_{k<i} P(tau>k).
// (C) a=1: statement (3) in miniature: for prefixes mod 2^b unmerged at time b, conditional probability q of
//     tau <= b+m; distribution of q, and by |h_b|.
// Dingus52, independent check. usage: b1_pairs J
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static inline long T(long v){ return (v&1)?(3*v+1)/2:v/2; }   // v may be any integer; C division: use floor for negatives
static inline long Tz(long v){ if(v&1) return (3*v+1)>>1; return v>>1; }  // arithmetic shift = floor, exact here
int main(int argc,char**argv){
  int J=atoi(argv[1]); long N=1L<<J;
  long as[]={1,2,3,5,7,17,255,257,4097,65537,-1,-3}; int na=12;
  printf("(A) P(tau_a > i), Haar on Z_2, exact on residues mod 2^%d\n",J);
  unsigned char *tau1=malloc(N); signed char *hb=NULL;
  for(int ai=0;ai<na;ai++){
    long a=as[ai]; long *cnt=calloc(J+2,sizeof(long)); // cnt[i]=#r with tau>i
    double *Eh2=calloc(J+2,sizeof(double)), *Pdiff=calloc(J+2,sizeof(double));
    for(long r=0;r<N;r++){
      long u=r,v=r+a; int h=0; int tau=J+1;
      for(int i=0;i<J;i++){
        // time i: check merged
        if(u==v && h==0){tau=i;break;}
        if(a==1){ Eh2[i]+=(double)h*h; if((u^v)&1) Pdiff[i]+=1; }
        int pu=u&1,pv=v&1; u=Tz(u); v=Tz(v); h+=pu-pv;
      }
      if(tau==J+1){ if(u==v&&h==0) tau=J; else if(a==1) Eh2[J]+=(double)h*h; }
      // unmerged r contributed Eh2 at all i<tau ; merged contribute h=0 afterwards (fine)
      for(int i=0;i<tau&&i<=J;i++) cnt[i]++;
      if(a==1) tau1[r]=(unsigned char)tau;
    }
    printf("a=%6ld:",a);
    for(int i=4;i<=J;i+=4) printf("  i=%d P=%.5f sqrt(i)P=%.4f",i,(double)cnt[i]/N,sqrt(i)*cnt[i]/N);
    printf("   [U's shape sqrt((1+ln(1+|a|))/(i+1)) at i=%d: %.4f]\n",J,sqrt((1+log(1+fabs((double)a)))/(J+1)));
    if(a==1){
      printf("(B) a=1 martingale check: i, E h_i^2, sum_{k<i}P(parities differ at k), sum_{k<i}P(tau>k), sqrt(i)\n");
      double s1=0,s2=0;
      for(int i=0;i<=J;i++){
        if(i%4==0&&i>0) printf("   i=%2d  Eh2=%.6f  sumPdiff=%.6f  sumPtau=%.6f  sqrt(i)=%.3f\n",i,Eh2[i]/N,s1,s2,sqrt(i));
        s1+=Pdiff[i]/N; s2+=(double)cnt[i]/N;
      }
    }
    free(cnt);free(Eh2);free(Pdiff); fflush(stdout);
  }
  // (C) conditional merge probability for a=1
  printf("(C) a=1: prefixes mod 2^b unmerged at b; q = P(tau<=b+m | prefix). Columns: unmerged fraction u_b; of the unmerged: share with q=0, q<0.1, q<0.25, q<0.5, mean q\n");
  int bs[]={8,12,16,20}; 
  for(int bi=0;bi<4;bi++){
    int b=bs[bi]; for(int m=4;m<=J-b && m<=12;m+=4){
      long nb=1L<<b, cont=1L<<m; long unm=0,z=0,l1=0,l25=0,l5=0; double sq=0;
      // also split by |h_b|: recompute h_b for prefix
      long byh_n[4]={0,0,0,0}; double byh_q[4]={0,0,0,0};
      for(long p=0;p<nb;p++){
        // prefix unmerged at b iff tau1[p] > b  (tau<=b depends on p mod 2^b; use representative p)
        if(tau1[p]<=b) continue;
        unm++;
        long mg=0; for(long c=0;c<cont;c++){ long r=p+(c<<b); if(tau1[r]<=b+m) mg++; }
        double q=(double)mg/cont; sq+=q; if(mg==0) z++; if(q<0.1) l1++; if(q<0.25) l25++; if(q<0.5) l5++;
        long u=p,v=p+1; int h=0; for(int i=0;i<b;i++){int pu=u&1,pv=v&1;u=Tz(u);v=Tz(v);h+=pu-pv;}
        int ah=abs(h); int k=ah==0?0:(ah<=1?1:(ah<=3?2:3)); byh_n[k]++; byh_q[k]+=q;
      }
      printf("  b=%2d m=%2d: u_b=%.5f | q=0: %.3f  q<0.1: %.3f  q<0.25: %.3f  q<0.5: %.3f  mean q=%.3f | by |h_b| in {0},{1},{2,3},{>=4}: share",b,m,(double)unm/nb,(double)z/unm,(double)l1/unm,(double)l25/unm,(double)l5/unm,sq/unm);
      for(int k=0;k<4;k++) printf(" %.3f",(double)byh_n[k]/unm);
      printf("  mean q"); for(int k=0;k<4;k++) printf(" %.3f",byh_n[k]?byh_q[k]/byh_n[k]:0.0);
      printf("\n"); fflush(stdout);
    }
  }
  return 0;
}
