/* Fast version of dcore.levels + D table for 3x+d (same algorithm as dcore.py; see there).
   usage: dtab d J Mmax out.tsv
   Writes rows: N m class value(double) residue_mod_2^64(hex, d==1 only; 2-adic integer)
   class: endpoint T^m y classified: 0=other, 1=cycle containing 1, 2.. = other cycles (d=5: 2=5-cycle,
   3=19-cycle, 4=23-cycle, 5=187/347 cycles). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef int64_t i64; typedef uint64_t u64;
static int D;
static i64 stepf(i64 x){ return (x&1) ? (3*x+D)>>1 : x>>1; }
static i64 modinv(i64 a, i64 m){ i64 g=m,x=0,x1=1,a1=a%m; if(a1<0)a1+=m; i64 b=a1; /* ext gcd */
  i64 old_r=b, r=m, old_s=1, s=0; while(r){ i64 q=old_r/r, t=old_r-q*r; old_r=r; r=t; t=old_s-q*s; old_s=s; s=t;}
  (void)g;(void)x;(void)x1; old_s%=m; if(old_s<0) old_s+=m; return old_s; }
static u64 inv64(u64 a){ u64 x=a; for(int i=0;i<6;i++) x*=2-a*x; return x; }
#define NCLS 6
static unsigned char *cls; static i64 CLSLIM = 4000000;
static void mark_cycle(i64 x0, int id){ i64 x=x0; do { if(x<CLSLIM) cls[x]=id; x=stepf(x);} while(x!=x0); }
int main(int argc, char**argv){
  D=atoi(argv[1]); int J=atoi(argv[2]); int Mmax=atoi(argv[3]); FILE*out=fopen(argv[4],"w");
  cls=calloc(CLSLIM,1);
  if(D==1){ mark_cycle(1,1); }
  else if(D==5){ mark_cycle(1,1); mark_cycle(5,2); mark_cycle(19,3); mark_cycle(23,4); mark_cycle(187,5); mark_cycle(347,5);}
  else if(D==7){ mark_cycle(5,2); }
  double *tab = calloc((size_t)(J+1)*(Mmax+1)*NCLS, sizeof(double));
  u64 *rtab = calloc((size_t)(J+1)*(Mmax+1)*NCLS, sizeof(u64));
  /* level 0 */
  i64 Sprev=1; double *gp=calloc(1,sizeof(double)); u64 *rp=calloc(1,sizeof(u64)); gp[0]=1.0; rp[0]=1;
  i64 ext=0; i64 P=1;
  for(int j=1;j<=J;j++){
    P*=3; i64 h=2*P/3; ext=(3*ext+ (D>0?D:-D))/2+2; if(D==1) ext=0;
    i64 S=P+ext+1;
    double *gn=calloc(S,sizeof(double)); u64 *rn=calloc(S,sizeof(u64));
    double *mu=calloc(P,sizeof(double)); u64 *mur=calloc(P,sizeof(u64));
    i64 inv2=(P+1)/2;
    for(i64 zp=0; zp<Sprev; zp++){
      double v=gp[zp]; u64 rv=rp[zp]; if(v==0.0 && rv==0) continue;
      i64 c=3*zp+D;
      if(D==1){ i64 r=(c%P)*inv2%P; mu[r]+=0.5*v; mur[r]+=rv; continue; }
      int Gs=0; while((1LL<<Gs)<=c) Gs++;
      for(int G=1; G<Gs; G++){
        i64 M=1LL<<G; i64 Pinv=modinv(P%M,M); i64 t=((-(c%M)+M)%M)*Pinv%M;
        i64 y=(c+P*t)>>G; if(y>=S){fprintf(stderr,"S overflow j=%d y=%lld S=%lld\n",j,(long long)y,(long long)S); return 1;}
        gn[y]+=ldexp(v,-G);
      }
      /* residue c*2^-Gs mod P */
      i64 r=c%P; for(int k=0;k<Gs;k++) r=r*inv2%P;
      mu[r]+=ldexp(v,-Gs);
    }
    /* cycle solve */
    i64 *cyc=malloc(h*sizeof(i64)); cyc[0]=1; for(i64 t=1;t<h;t++) cyc[t]=cyc[t-1]*2%P;
    double s=0, w=1; for(i64 n=0;n<h && n<1100;n++){ s+=w*mu[cyc[n]]; w*=0.5; }
    double g0 = (h<1000)? s/(1-ldexp(1.0,-(int)h)) : s;
    gn[cyc[0]]+=g0; double nxt=g0;
    for(i64 t=h-1;t>=1;t--){ double cur=mu[cyc[t]]+0.5*nxt; gn[cyc[t]]+=cur; nxt=cur; }
    if(D==1){
      u64 ss=0; for(i64 n=0;n<h;n++){ i64 e=h-n-1; if(e<64 && mur[cyc[n]]) ss+=mur[cyc[n]]<<e; }
      u64 den = (h<64)? ((1ULL<<h)-1) : (u64)-1; u64 gy=ss*inv64(den);
      for(i64 t=0;t<h;t++){ rn[cyc[t]]+=gy; gy=2*gy-mur[cyc[t]]; }
    }
    free(cyc); free(mu); free(mur); free(gp); free(rp); gp=gn; rp=rn; Sprev=S;
    /* endpoint pass for level j */
    for(i64 y=0;y<S;y++){
      double v=gp[y]; u64 rv=rp[y]; if(v==0.0 && rv==0) continue;
      i64 x=y; int cnt=0;
      for(int t=0;t<=Mmax;t++){
        if(t>=1 && (x&1) && j+cnt<=J){
          int c = (x<CLSLIM)? cls[x] : 0; size_t idx=((size_t)(j+cnt)*(Mmax+1)+t)*NCLS+c;
          tab[idx]+=v; rtab[idx]+=rv;
        }
        if(x&1) cnt++;
        if(j+cnt>J) break;
        x=stepf(x);
      }
    }
    fprintf(stderr,"level %d done S=%lld\n",j,(long long)S);
  }
  for(int N=1;N<=J;N++) for(int m=1;m<=Mmax;m++) for(int c=0;c<NCLS;c++){
    size_t idx=((size_t)N*(Mmax+1)+m)*NCLS+c;
    if(tab[idx]!=0.0 || rtab[idx]!=0) fprintf(out,"%d\t%d\t%d\t%.17g\t%016llx\n",N,m,c,tab[idx],(unsigned long long)rtab[idx]);
  }
  fclose(out); return 0;
}
