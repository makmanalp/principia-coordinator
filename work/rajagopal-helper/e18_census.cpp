// Sorbet101: own C++ transcription of the e<=18 reverse census (Python version too slow). 
#include <cstdio>
#include <cassert>
#include <algorithm>
using namespace std; using L=long long; using I=__int128;
L P[35]; int emax=18;
int mod9(int a){int x=1;for(int i=0;i<(a%6+6)%6;i++)x=2*x%9;return x;}
void test(L k,int m,int E,int h,int f,int g){
 int e=g+2*f,d=E+g-4; if(e>emax)return;
 if((I(1)<<max(d,0))*P[max(0,-e)]>(I(1)<<max(0,-d))*P[max(0,e)])return;
 L M=P[max(0,e)]; L b=f?-(k-P[m]):(-k);
 if(f&&g<0){if(b%P[min(-g,2)])return;b/=P[min(-g,2)];}
 if(d==0&&e==0&&b>=-12)return;
 if((mod9(812+d)*P[max(0,-e)]+b-M)%9)return;
 L y=f?b:9*b-M; int n=0,o=0,j=0,J=0; L a=-109;
 auto adv=[&](L&x,L mm,int&w){ if(x%2){x=3*x+mm;w++;} x/=2;};
 while(n<d){adv(y,M,o);n++;} while(j<-d){adv(a,1,J);j++;}
 for(;;){
  if(y==a*M&&o==e+2*f+J){printf("%d %d %d %lld %d %d %d %d %lld %d\n",f,e,d,b,n,j,h,h-d,k,E);return;}
  if(y>=-M||y==-5*M||(y==-17*M&&j>=9))return;
  if(j>10000){fprintf(stderr,"unresolved\n");abort();}
  adv(y,M,o);adv(a,1,J);n++;j++;
 }
}
void rec(L k,int m,int E,int h){
 if(m>emax||E>16)return;
 if(m==0){for(int g=-14;g<=0;g++)for(int f=0;f<=1;f++)test(k,m,E,h,f,g);}
 else for(int f=0;f<=1;f++)test(k,m,E,h,f,m);
 rec(2*k,m,E+1,h+1);
 if(k==1&&m==0)return;
 L l=2*k+P[m]; if(l%3==0)rec(l/3,m,E,h+1); else rec(l,m+1,E,h+1);
}
int main(){P[0]=1;for(int i=1;i<35;i++)P[i]=3*P[i-1];rec(1,0,0,0);}
