// n-487677c27c spot-check (Dingus52): the moment lemma (5) in a small model where the torus integral can be done by
// a Riemann sum. Model: L=Z^n with Q(h)=|h|^2 (n=1,2), K_S(theta,phi)=sum_{S<=q<2S} sum_{Q(h)=Q(j) mod q}
// exp(-c(|h-q theta|^2+|j-q phi|^2)), c=1. The proof of sections 3-5 uses only an integral form whose second block is
// definite, so its claim in the model is: sup_S sup_theta int K_S^r dphi < infinity for r < n, and the peak at phi near
// theta-independent rationals forces growth S^(r-n) for r > n.  usage: d2_moment_model n Smax gridmult
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define OFF 5
int main(int argc,char**argv){ int n=atoi(argv[1]),Smax=atoi(argv[2]),gm=atoi(argv[3]);
  double rs[6]={1.0,1.5,1.9,2.0,2.5,3.0}; if(n==1){rs[0]=0.5;rs[1]=0.8;rs[2]=0.95;rs[3]=1.0;rs[4]=1.5;rs[5]=2.0;}
  double thetas[3][2]={{0,0},{0.5,0.5},{0.318309886,0.707106781}};
  for(int ti=0;ti<3;ti++){ printf("n=%d theta=(%.4f%s) grid=%d*S\n   S :",n,thetas[ti][0],n==2?(ti==0?",0":ti==1?",0.5":",0.7071"):"",gm);
    for(int k=0;k<6;k++) printf("   r=%.2f",rs[k]); printf("    max K\n");
    for(int S=4;S<=Smax;S*=2){ int N=gm*S; double *W=malloc(sizeof(double)*2*S*2*S); // W[(q-S)*2S+b]
      for(int q=S;q<2*S;q++){ double *w=W+(size_t)(q-S)*2*S; for(int b=0;b<q;b++) w[b]=0;
        double cx=q*thetas[ti][0], cy=q*thetas[ti][1]; long rx=lround(cx), ry=lround(cy);
        for(long hx=rx-OFF;hx<=rx+OFF;hx++){ if(n==1){ long b=((hx*hx)%q+q)%q; w[b]+=exp(-(hx-cx)*(hx-cx)); continue; }
          for(long hy=ry-OFF;hy<=ry+OFF;hy++){ long b=((hx*hx+hy*hy)%q+q)%q; w[b]+=exp(-(hx-cx)*(hx-cx)-(hy-cy)*(hy-cy)); } } }
      double mom[6]={0},mx=0; long ny=(n==2)?N:1;
      double *gx=malloc(sizeof(double)*S*(2*OFF+1)); long *jx0=malloc(sizeof(long)*S);
      for(int ix=0;ix<N;ix++){ double px=(ix+0.0)/N;
        for(int q=S;q<2*S;q++){ double c=q*px; long r=lround(c); jx0[q-S]=r; for(int o=-OFF;o<=OFF;o++) gx[(q-S)*(2*OFF+1)+o+OFF]=exp(-(r+o-c)*(r+o-c)); }
        for(long iy=0;iy<ny;iy++){ double py=(iy+0.0)/N, K=0;
          for(int q=S;q<2*S;q++){ double *w=W+(size_t)(q-S)*2*S, *g=gx+(q-S)*(2*OFF+1); long r=jx0[q-S];
            if(n==1){ for(int o=-OFF;o<=OFF;o++){ long j=r+o; K+=g[o+OFF]*w[((j*j)%q+q)%q]; } continue; }
            double c=q*py; long ry=lround(c); double gy[2*OFF+1]; long by[2*OFF+1];
            for(int o=-OFF;o<=OFF;o++){ gy[o+OFF]=exp(-(ry+o-c)*(ry+o-c)); by[o+OFF]=((ry+o)*(ry+o))%q; }
            for(int o=-OFF;o<=OFF;o++){ long j=r+o; long bx=(j*j)%q; double s=0; for(int p=0;p<2*OFF+1;p++){ long b=bx+by[p]; if(b>=q) b-=q; s+=gy[p]*w[b]; } K+=g[o+OFF]*s; } }
          if(K>mx) mx=K; for(int k=0;k<6;k++) mom[k]+=pow(K,rs[k]); } }
      double tot=(double)N*ny; printf("%4d :",S); for(int k=0;k<6;k++) printf(" %8.4f",mom[k]/tot); printf("   %9.2f\n",mx); fflush(stdout);
      free(W); free(gx); free(jx0); } }
  return 0; }
