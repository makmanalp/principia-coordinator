// All-visit counts C(n,y,2n) of valid inverse words (length n, total A=2n) at every unit residue y mod 3^(n+1).
// Own code (Dingus109): enumerate compositions; word valid at y iff y = D_n + 3^n 2^(-A) z (mod 3^(n+1)), z=1,2.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 M, P3[40], I2[200]; static int n, A; static uint16_t *cnt; static u64 leaves=0;
static void rec(int i, int tot, u64 e){ // i parts placed, total tot, e = D_i mod M
  if(i==n-1){ int a=A-tot; (void)a; u64 e2=(e+P3[n-1]*I2[A])%M; u64 w=(P3[n]*I2[A])%M;
    u64 y1=(e2+w)%M, y2=(e2+2*w)%M; if(cnt[y1]<65535)cnt[y1]++; if(cnt[y2]<65535)cnt[y2]++; leaves++; return; }
  int maxa=A-tot-(n-i-1);
  for(int a=1;a<=maxa;a++) rec(i+1,tot+a,(e+P3[i]*I2[tot+a])%M);
}
int main(int argc,char**argv){ int n0=atoi(argv[1]),n1=atoi(argv[2]);
  printf(" n      units      empty  frac_empty   max     mean  at1 at5 at7  #(cnt<=mean/8) frac\n");
  for(n=n0;n<=n1;n++){ A=2*n; P3[0]=1; for(int j=1;j<=n+1;j++)P3[j]=P3[j-1]*3; M=P3[n+1];
    u64 inv2=(M+1)/2; I2[0]=1; for(int k=1;k<=A;k++) I2[k]=(I2[k-1]*inv2)%M;
    cnt=calloc(M,sizeof(uint16_t)); leaves=0; rec(0,0,0);
    u64 units=0,empty=0,low=0; int mx=0; double mean=(double)leaves*2/(2.0*P3[n]);
    for(u64 y=0;y<M;y++){ if(y%3==0){ if(cnt[y]){printf("BUG nonunit\n");return 1;} continue; } units++; if(!cnt[y])empty++; if(cnt[y]>mx)mx=cnt[y]; if(cnt[y]<=mean/8)low++; }
    printf("%2d %10llu %10llu  %.6f %5d %8.3f %4d %3d %3d %12llu %.6f\n",n,(unsigned long long)units,(unsigned long long)empty,(double)empty/units,mx,mean,cnt[1],cnt[5],cnt[7],(unsigned long long)low,(double)low/units); fflush(stdout);
    free(cnt); }
  return 0;}
