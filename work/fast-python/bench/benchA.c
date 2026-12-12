/* C/GMP version of benchA.py 'int' and 'block' modes (same starts via seeded hex file). */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
int main(int argc,char**argv){
  int block=strcmp(argv[1],"block")==0; int M=atoi(argv[2]); FILE*f=fopen(argv[3],"r");
  int K=16; mpz_t *A=0; unsigned long *B=0;
  if(block){ A=malloc(sizeof(mpz_t)<<K); B=malloc(sizeof(long)<<K);
    for(unsigned r=0;r<(1u<<K);r++){ mpz_init_set_ui(A[r],1ul<<K); unsigned long b=r;
      for(int i=0;i<K;i++){ if(b&1){ mpz_mul_ui(A[r],A[r],3); b=3*b+1; } mpz_tdiv_q_2exp(A[r],A[r],1); b>>=1; } B[r]=b; } }
  mpz_t x,t,s; mpz_inits(x,t,s,NULL); char buf[4000]; struct timespec t0,t1; double tot=0; unsigned long chk=0;
  while(fscanf(f,"%3999s",buf)==1){ mpz_set_str(x,buf,16);
    clock_gettime(CLOCK_MONOTONIC,&t0); int m=M;
    if(block) while(m>=K){ unsigned long r=mpz_getlimbn(x,0)&((1ul<<K)-1); mpz_tdiv_q_2exp(x,x,K); mpz_mul(x,x,A[r]); mpz_add_ui(x,x,B[r]); m-=K; }
    for(;m>0;m--){ if(mpz_odd_p(x)){ mpz_mul_ui(x,x,3); mpz_add_ui(x,x,1);} mpz_tdiv_q_2exp(x,x,1); }
    clock_gettime(CLOCK_MONOTONIC,&t1); tot+=(t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec);
    chk+=mpz_fdiv_ui(x,1000003); }
  printf("%s chk %lu sec %.4f\n",argv[1],chk%1000003,tot); return 0; }
