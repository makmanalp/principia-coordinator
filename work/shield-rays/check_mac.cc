#include <iostream>
#include <vector>
#include <numeric>
#include <cassert>
#include <cstdint>
#include <string>
#include <cctype>
using namespace std;
using U=unsigned __int128;
using L=uint64_t;
struct Z{
 U l=0,h=0;
 Z operator+(Z b)const{
    U a=l+b.l,v=h+b.h+(a<l);
    assert(v>=h && v>=b.h);
    return {a,v};
 }
 Z half()const{return {(l>>1)|(h<<127),h>>1};}
 bool operator==(Z a)const{return a.h==h && a.l==l;}
};
struct V {Z x;int k,c;};
struct H {unsigned stamp;int idx;};
vector<V> level[64];
vector<int> parentv;
vector<H> table;
int mask;
unsigned generation;
inline int root(int x){while(x!=parentv[x]){parentv[x]=parentv[parentv[x]];x=parentv[x];}return x;}
Z pow3[150];int limit;
L countleaf,total,missing,visits,hist[64];
void visit(int d,L residue,int lo,int hi){
 ++visits;
 if(lo==hi){
   ++countleaf; total+=1ull<<(limit-d); hist[d]++;
   cout<<residue<<" "<<(1ull<<d)<<"\n";return;
 }
 if(d==limit){missing++;return;}
 auto& old=level[d];auto& next=level[d+1];
 for(int bit=0;bit<2;bit++){
   next.clear();++generation;assert(generation);
   iota(parentv.begin(),parentv.end(),0);
   for(const auto& a:old){
     int k=a.k;Z y=bit?a.x+pow3[k]:a.x;
     if(y.l&1){y=y+y+y+Z{1,0};k++;}
     y=y.half();
     L h=(((L)y.l*0x9e3779b97f4a7c15ULL)^(k*0x8cb92ba72f3d8dd7ULL)^((L)(y.l>>64)*0x94d049bb133111ebULL));
     unsigned i=(h^(h>>31))&mask;
     for(;;i=(i+1)&mask){
       auto& slot=table[i];
       if(slot.stamp!=generation){
         slot={generation,(int)next.size()};next.push_back({y,k,a.c});break;
       }
       auto& b=next[slot.idx];
       if(b.k==k && y==b.x){if(a.c!=b.c){int v=root(a.c),w=root(b.c);parentv[v]=w;}break;}
     }
   }
   int l=root(lo),r=root(hi);
   if(l!=r)for(auto& f:next)f.c=root(f.c);
   visit(d+1,residue+((L)bit<<d),l,r);
 }
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 assert(argc==2);limit=stoi(argv[1]);assert(limit>=0&&limit<61);
 pow3[0]={1,0};
 for(int i=1;i<150;i++){auto x=pow3[i-1];pow3[i]=x+x+x;}
 int nodes,n;cin>>nodes>>n;assert(n>=2);
 parentv.resize(n);int m=16;while(m<3*nodes)m*=2;
 mask=m-1;table.resize(m);
 for(int i=0;i<=limit;i++)level[i].reserve(nodes);
 for(int i=0;i<nodes;i++){
   string s;int k,c;cin>>s>>k>>c;assert(k+limit<149&&k>=0&&c>=0&&c<n&&cin);
   Z a;
   for(char ch:s){assert(isdigit(ch));auto y=a+a;auto z=y+y;a=z+z+y+Z{U(ch-'0'),0};}
   level[0].push_back({a,k,c});
 }
 visit(0,0,0,1);
 cerr<<"leaves "<<countleaf<<" mass "<<total<<"/"<<(1ull<<limit)<<" missing "<<missing<<" nodes "<<visits<<" hist";
 for(int i=0;i<=limit;i++)if(hist[i])cerr<<" "<<i<<":"<<hist[i];
 cerr<<"\n";
}
