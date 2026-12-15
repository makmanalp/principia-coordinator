// own code (Dingus105): exact-ish law of the random series Y = sum 3^{i-1}/2^{A_i} mod 3^{k+1} (a_i iid geometric 2^-a), via Y = 2^{-a}(1+3Y').
// prints, for k=1..KMAX and sigma=1,2: D(Q_{sigma,k}||U_k), D(U_k||Q_{sigma,k}), min normalized atom 3^k*2*Q... and min next-trit conditional probability.
// exponents truncated at a<=AMAX=80 and renormalized (tail mass 2^-80).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#define AMAX 80
int main(int argc,char**argv){ int KMAX=atoi(argv[1]);
  uint64_t n=3; // modulus 3^{k+1}, start k=0: law of Y mod 3: P(1)=1/3,P(2)=2/3
  double *q=malloc(sizeof(double)*3); q[0]=0;q[1]=1.0/3;q[2]=2.0/3;
  for(int k=1;k<=KMAX;k++){ uint64_t n2=n*3; double *q2=calloc(n2,sizeof(double));
    // Y mod n2 = 2^{-a}(1+3Y') ; for each Y' mod n and a: r = (1+3y')*inv2^a mod n2
    uint64_t inv2=(n2+1)/2;
    for(uint64_t y=0;y<n;y++){ if(q[y]==0) continue; uint64_t r=(1+3*y)%n2; double w=q[y];
      for(int a=1;a<=AMAX;a++){ r=(unsigned __int128)r*inv2%n2; w*=0.5; q2[r]+=w; } }
    double tot=0; for(uint64_t r=0;r<n2;r++) tot+=q2[r]; for(uint64_t r=0;r<n2;r++) q2[r]/=tot;
    // stats per sigma
    for(int s=1;s<=2;s++){ double ps=0; for(uint64_t r=s;r<n2;r+=3) ps+=q2[r]; double D=0,Dr=0,mn=1e9,mx=0; uint64_t cnt=n2/3;
      for(uint64_t r=s;r<n2;r+=3){ double p=q2[r]/ps*cnt; if(p<mn)mn=p; if(p>mx)mx=p; D+=p/cnt*log(p); Dr+=-log(p)/cnt; }
      printf("k=%d sigma=%d  D(Q||U)=%.4f  0.5*ln k=%.4f  D(U||Q)=%.4f  D(U||Q)/k=%.4f  min dens=%.4f max dens=%.2f\n",k,s,D,0.5*log(k),Dr,Dr/k,mn,mx); }
    // min next-trit conditional prob: prefix mod n (k trits incl first), next trit
    double dl=1; for(uint64_t r=0;r<n;r++){ if(r%3==0) continue; double a=q2[r],b=q2[r+n],c=q2[r+2*n],t=a+b+c; double m=fmin(a,fmin(b,c))/t; if(m<dl) dl=m; }
    printf("   min next-trit conditional probability at prefix length %d: %.4f\n",k,dl);
    free(q); q=q2; n=n2; }
  return 0; }
