// own: h_k = H_s^k 1 on unit residues mod 3^(k+1); prints mean, m_p (negative power mean), min, growth ratios
// ./hk s p kmax [wfile d rho]  -- optional: check u_k(j) >= rho^k w(j)/max w  (page-5 lemma) 
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
int main(int argc,char**argv){
  double s=atof(argv[1]), p=atof(argv[2]); int kmax=atoi(argv[3]);
  double co[19]; for(int a=1;a<=18;a++) co[a]=pow(3.0/pow(2.0,a),s);
  int d=0; double rho=0,*w=NULL,maxw=0; uint64_t Md=1;
  if(argc>4){ d=atoi(argv[5]); rho=atof(argv[6]); for(int i=0;i<d;i++)Md*=3; w=calloc(Md,8); FILE*f=fopen(argv[4],"rb"); for(uint64_t j=0;j<Md;j++){ if(j%3==0)continue; int64_t x; fread(&x,8,1,f); w[j]=(double)x; if(w[j]>maxw)maxw=w[j]; } fclose(f);} 
  uint64_t m=3; double *h=malloc(3*8); h[0]=0;h[1]=1;h[2]=1; // h_0 on residues mod 3
  double pm=1,pmean=1,pmin=1;
  for(int k=1;k<=kmax;k++){ uint64_t m2=3*m; double *g=malloc(m2*8); // h_k on residues mod 3^(k+1); children mod 3^k = m
    for(uint64_t y=0;y<m2;y++){ g[y]=0; if(y%3==0) continue; uint64_t x=y; double acc=0;
      for(int a=1;a<=18;a++){ x=(2*x)%m2; uint64_t r = (k>=1? x%9 : 0); // m2>=9 for k>=1
        if(r==4||r==7) acc+=co[a]*h[((x-1)/3)%m]; }
      g[y]=acc; }
    free(h); h=g; m=m2;
    double sum=0,neg=0,mn=1e300; uint64_t n=0; for(uint64_t y=0;y<m;y++){ if(y%3==0)continue; n++; sum+=h[y]; neg+=pow(h[y],-p); if(h[y]<mn)mn=h[y]; }
    double mean=sum/n, mp=pow(neg/n,-1.0/p);
    printf("k=%2d mean=%.6g (x%.5f) m_p=%.6g (x%.5f) min=%.6g (x%.5f)",k,mean,mean/pmean,mp,mp/pm,mn,mn/pmin);
    pmean=mean;pm=mp;pmin=mn;
    if(w && m>=Md){ // u_k(j): m_p over residues = j mod 3^d
      double *nj=calloc(Md,8); for(uint64_t y=0;y<m;y++){ if(y%3)nj[y%Md]+=pow(h[y],-p);} double worst=1e300; double cnt=(double)(m/Md);
      for(uint64_t j=0;j<Md;j++){ if(j%3==0)continue; double u=pow(nj[j]/cnt,-1.0/p); double r=u/(pow(rho,k)*w[j]/maxw); if(r<worst)worst=r; }
      printf("  min_j u_k(j)/(rho^k w_j/maxw)=%.4f",worst); free(nj); }
    printf("\n"); }
  return 0; }
