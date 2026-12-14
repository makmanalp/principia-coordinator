/* phase.c  (Pandoro80, stdlib C)  first-minimum phase F = log2 x + k log2 3 - t
   for T_d(x) = x/2 (even), (3x+d)/2 (odd), x = 1..N, worlds d = 1, 5, -1.
   Recursion: run x until the orbit first drops below x (value v): then
   m(x)=m(v), F(x) = F(v) + log2 x - log2 v + g*k0 - t0.  If the orbit returns
   to x first, x is the minimum of its cycle: F(x)=log2 x, new fate.
   Output: basin table, then for j = 4..Jmax: entropy of [F]_1 and of F on the
   line at mesh 2^-j, overlaps sum min(mu_A,mu_B) between fate laws, a random-
   label null with the same split, the even/odd split (exactly overlapping in
   the limit since F(2y)=F(y)), and (d=1) the "visited 13" split.
   usage: phase d log2N Jmax                                               */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#define MAXF 16
static double G;
static int cmpd(const void*a,const void*b){uint64_t x=*(const uint64_t*)a,y=*(const uint64_t*)b;return x<y?1:(x>y?-1:0);}
static uint64_t hsh(uint64_t x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}
int main(int argc,char**argv){
  int d=atoi(argv[1]); int L=atoi(argv[2]); int J=atoi(argv[3]);
  uint64_t N=1ULL<<L; G=log2(3.0);
  double *F=malloc((N+1)*sizeof(double)); uint8_t *fa=malloc(N+1), *v13=malloc(N+1);
  int64_t cyc[MAXF]; int nf=0; uint64_t cnt[MAXF]={0};
  /* precompute cycles: Brent from every x <= 2^16; mark elements (< MS) with fate id+1 */
  const int64_t MS=1LL<<26; uint8_t *cm=calloc(MS,1);
  for(int64_t x0=1;x0<=65536;x0++){
    int64_t a=x0,b=x0; long pw=1,lam=1; 
    #define ST(z) ((z)&1?(3*(z)+d)/2:(z)/2)
    b=ST(a); while(a!=b){ if(pw==lam){a=b;pw*=2;lam=0;} b=ST(b); lam++; if(lam>1000000){fprintf(stderr,"no cycle %lld\n",(long long)x0);exit(1);} }
    if(b<MS && cm[b]) continue;
    int64_t c=b,mn=b; do{ c=ST(c); if(c<mn)mn=c; }while(c!=b);
    if(nf>=MAXF){fprintf(stderr,"too many fates\n");exit(1);}
    cyc[nf]=mn; c=b; do{ if(c>=MS){fprintf(stderr,"big cycle elt\n");exit(1);} cm[c]=nf+1; c=ST(c);}while(c!=b); nf++;
  }
  for(uint64_t x=1;x<=N;x++){
    int64_t v=(int64_t)x; long k0=0,t0=0; int seen13=(x==13);
    for(;;){
      if(v&1){ v=(3*v+d)/2; k0++; } else v/=2;
      t0++;
      if(v==13) seen13=1;
      if(v<(int64_t)x || v==(int64_t)x) break;
      if(v<MS && cm[v] && cyc[cm[v]-1]>=(int64_t)x){ v=-(int64_t)cm[v]; break; } /* x is its orbit minimum */
      if(t0>100000){fprintf(stderr,"long orbit %llu\n",(unsigned long long)x);exit(1);}
      if(v>(int64_t)4e18){fprintf(stderr,"overflow %llu\n",(unsigned long long)x);exit(1);}
    }
    if(v==(int64_t)x || v<1){ /* x is the minimum of its whole orbit: F = log2 x */
      int id = (v<1)? (int)(-v)-1 : cm[x]-1;
      if(id<0){fprintf(stderr,"unmarked cycle min %llu\n",(unsigned long long)x);exit(1);}
      fa[x]=id; F[x]=log2((double)x); v13[x]=(x==13);
    } else {
      fa[x]=fa[v]; v13[x]= seen13 || v13[v];
      F[x]=F[v]+log2((double)x)-log2((double)v)+G*k0-t0;
    }
    cnt[fa[x]]++;
  }
  printf("# world 3x%+d, N=2^%d\n# fates (cycle min: basin fraction)\n",d,L);
  for(int i=0;i<nf;i++) printf("fate %lld : %.6f\n",(long long)cyc[i],(double)cnt[i]/N);
  /* histograms at mesh 2^-J on the circle; line: offset FMIN */
  uint64_t B=1ULL<<J; double FMIN=-16.0; uint64_t LB=(uint64_t)(32.0*B);
  uint32_t *hc=calloc(B*MAXF,4), *hl=calloc(LB,4), *hr0=calloc(B,4),*hr1=calloc(B,4),*he=calloc(B,4),*ho=calloc(B,4),*h13=calloc(B,4),*hn13=calloc(B,4);
  /* random null: label 1 with prob = fraction of fate 0 */
  double p0=(double)cnt[0]/N; if(nf==1) p0=0.475; uint64_t n13=0;
  for(uint64_t x=1;x<=N;x++){
    double f=F[x]; double fr=f-floor(f); uint64_t c=(uint64_t)(fr*B); if(c>=B)c=B-1;
    hc[fa[x]*B+c]++;
    double lf=(f-FMIN)*B; if(lf<0||lf>=LB){fprintf(stderr,"line range %g\n",f);exit(1);} hl[(uint64_t)lf]++;
    if((double)(hsh(x)>>11)/9007199254740992.0 < p0) hr0[c]++; else hr1[c]++;
    if(x&1) ho[c]++; else he[c]++;
    if(v13[x]){h13[c]++;n13++;} else hn13[c]++;
  }
  printf("# d=1 visited-13 fraction %.6f\n",(double)n13/N);
  printf("# j | H_circle  H_line  j-0.5log2j | H_c-(j-.5log2j) | overlaps: fate0-vs-each-other-fate ... | null(random split p0) | even/odd | 13/not13\n");
  for(int j=2;j<=J;j++){
    uint64_t Bj=1ULL<<j, sh=J-j; double Hc=0,Hl=0;
    /* circle entropy */
    for(uint64_t c=0;c<Bj;c++){ uint64_t s=0; for(int i=0;i<nf;i++) for(uint64_t u=c<<sh;u<((c+1)<<sh);u++) s+=hc[i*B+u]; if(s){double p=(double)s/N;Hc-=p*log2(p);} }
    for(uint64_t c=0;c<(LB>>sh);c++){ uint64_t s=0; for(uint64_t u=c<<sh;u<((c+1)<<sh);u++) s+=hl[u]; if(s){double p=(double)s/N;Hl-=p*log2(p);} }
    printf("%2d | %8.4f %8.4f %8.4f | %7.4f |",j,Hc,Hl,j-0.5*log2((double)j),Hc-(j-0.5*log2((double)j)));
    { uint64_t *agg=calloc(Bj,8); for(uint64_t c=0;c<Bj;c++) for(int i=0;i<nf;i++) for(uint64_t u=c<<sh;u<((c+1)<<sh);u++) agg[c]+=hc[i*B+u];
      qsort(agg,Bj,8,cmpd); double cum=0; long n50=-1,n90=-1; for(uint64_t c=0;c<Bj;c++){cum+=agg[c]; if(n50<0&&cum>=0.5*N)n50=c+1; if(n90<0&&cum>=0.9*N){n90=c+1;break;}}
      printf(" log2(cells50)-j+.5log2j=%.3f log2(cells90)-j+.5log2j=%.3f |",log2((double)n50)-j+0.5*log2((double)j),log2((double)n90)-j+0.5*log2((double)j)); free(agg);}
    #define OV(A,na,Bv,nb) ({double o=0; for(uint64_t c=0;c<Bj;c++){uint64_t a=0,b=0; for(uint64_t u=c<<sh;u<((c+1)<<sh);u++){a+=(A)[u];b+=(Bv)[u];} double pa=(double)a/(na),pb=(double)b/(nb); o+= pa<pb?pa:pb;} o;})
    for(int i=1;i<nf;i++) if(cnt[i]>0) printf(" %.4f",OV(hc,cnt[0],hc+i*B,cnt[i]));
    uint64_t nr0=0,nr1=0,ne=0,no=0; for(uint64_t c=0;c<B;c++){nr0+=hr0[c];nr1+=hr1[c];ne+=he[c];no+=ho[c];}
    printf(" | %.4f | %.4f",OV(hr0,nr0,hr1,nr1),OV(he,ne,ho,no));
    if(n13>0 && n13<N) printf(" | %.4f",OV(h13,n13,hn13,N-n13));
    printf("\n");
  }
  return 0;
}
