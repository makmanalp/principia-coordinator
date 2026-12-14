// Section 14 of anton's "Angular energy across Collatz scales" (n-51a0e924b9): own recomputation of the line count.
// v = (-q', q), w = (a', -a): a/q reduced in [R^(-1+l), R^(-1+h)], M <= q <= Y, q a' - q' a = 1, 0 <= q' < q.
// For primitive u, T = det(u,v), r = det(w,u), so u = T w + r v.  Checks: r = 0 => |T| = 1; r != 0 => gcd(T,r) = 1;
// v's with the same (u,T,r) differ by multiples of T*u; line population <= C ((U+|T|R^h)/M)(1+Y/(|T|U)) <~ R^h U.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
typedef struct { ll T, r, x, y; } rec;
static ll gcdl(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ ll t=a%b; a=b; b=t;} return a; }
static ll inv(ll a, ll q){ ll t=0,nt=1,r=q,nr=a%q; while(nr){ ll k=r/nr, x=t-k*nt; t=nt; nt=x; x=r-k*nr; r=nr; nr=x;} if(t<0)t+=q; return t; }
static int cmp(const void*p,const void*q){ const rec*a=p,*b=q; if(a->T!=b->T) return a->T<b->T?-1:1; if(a->r!=b->r) return a->r<b->r?-1:1; if(a->x!=b->x) return a->x<b->x?-1:1; return a->y<b->y?-1:(a->y>b->y); }
int main(int argc,char**argv){
  double R=atof(argv[1]), l=atof(argv[2]), h=atof(argv[3]); int Umax=atoi(argv[4]);
  double M=R/2, Y=2*R, Rh=pow(R,h);
  size_t cap=1<<20, nv=0; ll *vx=malloc(cap*8),*vy=malloc(cap*8),*wx=malloc(cap*8),*wy=malloc(cap*8);
  double wmin=1e18,wmax=0;
  for(ll q=(ll)ceil(M); q<=(ll)Y; q++){
    ll alo=(ll)ceil(q*pow(R,-1+l)), ahi=(ll)floor(q*pow(R,-1+h)); if(alo<1) alo=1;
    for(ll a=alo;a<=ahi;a++){ if(gcdl(a,q)!=1) continue;
      ll qp=(q - inv(a,q))%q; ll ap=(1+qp*a)/q; if(q*ap-qp*a!=1){ printf("bezout fail\n"); return 1; }
      if(nv==cap){ cap*=2; vx=realloc(vx,cap*8); vy=realloc(vy,cap*8); wx=realloc(wx,cap*8); wy=realloc(wy,cap*8); }
      vx[nv]=-qp; vy[nv]=q; wx[nv]=ap; wy[nv]=-a; double wl=hypot((double)ap,(double)a); if(wl<wmin)wmin=wl; if(wl>wmax)wmax=wl; nv++; } }
  printf("R=%.0f l=%.6f h=%.6f: M=%.0f Y=%.0f #v=%zu R^l=%.2f R^h=%.2f |w| in [%.1f, %.1f]\n",R,l,h,M,Y,nv,pow(R,l),Rh,wmin,wmax);
  rec *buf=malloc(nv*sizeof(rec));
  ll inc=0, par=0, parbad=0, badgcd=0, lines=0, gaps=0, badgap=0, maxline=0, ndir=0, t0=0; double ws=0, wf=0; ll wu[5]={0};
  for(int ux=0; ux<=Umax; ux++) for(int uy=-Umax; uy<=Umax; uy++){
    if(ux==0 && uy<=0) continue; if(gcdl(ux,uy)!=1) continue; double U=hypot(ux,uy); if(U>Umax) continue; ndir++;
    size_t n=0;
    for(size_t i=0;i<nv;i++){ ll T=ux*vy[i]-uy*vx[i]; ll r=wx[i]*uy-wy[i]*ux;
      if(T*wx[i]+r*vx[i]!=ux || T*wy[i]+r*vy[i]!=uy){ printf("basis identity fail\n"); return 1; }
      if(T==0){ t0++; continue; }
      if(r==0){ par++; if(T!=1&&T!=-1) parbad++; continue; }
      if(gcdl(T,r)!=1) badgcd++;
      buf[n].T=T; buf[n].r=r; buf[n].x=vx[i]; buf[n].y=vy[i]; n++; }
    inc+=n; qsort(buf,n,sizeof(rec),cmp);
    size_t i=0; while(i<n){ size_t j=i; while(j<n && buf[j].T==buf[i].T) j++;
      ll c=j-i; lines++; ll at=llabs(buf[i].T);
      double fine=((U+at*Rh)/M)*(1+Y/(at*U)), simple=Rh*U;
      if(c/fine>wf) wf=c/fine;
      if(c/simple>ws){ ws=c/simple; wu[0]=ux; wu[1]=uy; wu[2]=buf[i].T; wu[3]=c; }
      if(c>maxline) maxline=c;
      for(size_t k=i+1;k<j;k++) if(buf[k].r==buf[k-1].r){ gaps++; ll dx=buf[k].x-buf[k-1].x, dy=buf[k].y-buf[k-1].y;
        // must be an integer multiple of T*u
        ll Tu_x=buf[i].T*ux, Tu_y=buf[i].T*uy; int ok = (dx*uy-dy*ux==0);
        if(ok){ if(Tu_x!=0) ok = (dx%Tu_x==0); if(ok && Tu_y!=0) ok=(dy%Tu_y==0); }
        if(!ok) badgap++; }
      i=j; } }
  printf("  directions=%lld (|u|<=%d): nonparallel incidences=%lld on %lld lines; parallel=%lld, of which |T|!=1: %lld; T=0: %lld\n",ndir,Umax,inc,lines,par,parbad,t0);
  printf("  gcd(T,r)!=1: %lld ; consecutive gaps with equal (u,T,r): %lld, not a multiple of T*u: %lld\n",badgcd,gaps,badgap);
  printf("  max line population=%lld ; max count/(R^h U)=%.4f at u=(%lld,%lld) T=%lld count=%lld ; max count/fine bound=%.4f\n",maxline,ws,wu[0],wu[1],wu[2],wu[3],wf);
  return 0; }
