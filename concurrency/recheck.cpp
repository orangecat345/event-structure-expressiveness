// Alternative enumeration using forced unions and brute-force cliques.
// Order differs from face.cpp. Each block carries one successor per event.
#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <cstdlib>
using namespace std;
constexpr int lim=12;
const char *names[]={"","b","c","cb","ca","cab","d","da"};
const int edge[8][4]={{-1,1,2,6},{-1,-1,-1,-1},{4,3,-1,-1},{5,-1,-1,-1},
                     {-1,5,-1,-1},{-1,-1,-1,-1},{7,-1,-1,-1},{-1,-1,-1,-1}};
struct Block {
 int yes,no,out[8];bool fixed;
};
struct State {
 unsigned char p[64];
 Block r[64];
 int count;
 bool merge(int x,int y){
   x=p[x];y=p[y];if(x==y)return true;
   if(r[y].fixed)swap(x,y);
   if(r[y].fixed||(r[x].yes&r[y].no)||(r[x].no&r[y].yes))return false;
   for(auto& z:p)if(z==y)z=x;
   r[x].yes|=r[y].yes; r[x].no|=r[y].no;
   int a[8],b[8],m=0;
   for(int e=0;e<8;e++){
     int &s=r[x].out[e],t=r[y].out[e];
     if(s<0)s=t;
     else if(t>=0){a[m]=s;b[m]=t;m++;}
   }
   for(int j=0;j<m;j++)if(!merge(a[j],b[j]))return false;
   return true;
 }
};
long long hist[13][13]={},nodes=0;
void leaf(const State& s){
 int k=0,id[64],roots[12];
 for(int i=0;i<64;i++)if(i==s.p[i]){roots[k]=i;id[i]=k++;}
 if(k!=s.count)abort();
 bool bad[12][12]={};
 for(int i=0;i<k;i++)for(int j=0;j<k;j++) {
    auto &x=s.r[roots[i]], &y=s.r[roots[j]];
    bad[i][j]=(x.yes&y.no)||(y.yes&x.no);
 }
 bool more=true;
 while(more){
   more=false;
   for(int i=0;i<k;i++)for(int j=0;j<i;j++)if(!bad[i][j])
     for(int e=0;e<8;e++){
       int x=s.r[roots[i]].out[e],y=s.r[roots[j]].out[e];
       if(x>=0&&y>=0&&bad[id[s.p[x]]][id[s.p[y]]]){
         bad[i][j]=bad[j][i]=more=true;break;
       }
     }
 }
 int best=0;
 for(unsigned m=1;m<(1u<<k);m++){
   int sz=__builtin_popcount(m);
   if(sz<=best)continue;
   bool ok=true;
   for(unsigned a=m;a&&ok;a&=a-1)
     for(unsigned b=a&(a-1);b;b&=b-1)if(!bad[__builtin_ctz(a)][__builtin_ctz(b)]){ok=false;break;}
   if(ok)best=sz;
 }
 hist[k][best]++;
}
int orderBy[64],score[64];
void dfs(const State& s){
 nodes++;
 int x=-1;
 for(auto j:orderBy)if(!s.r[s.p[j]].fixed){x=s.p[j];break;}
 if(x<0){leaf(s);return;}
 for(int i=0;i<64;i++)if(s.p[i]==i&&s.r[i].fixed){
   if((s.r[x].yes&s.r[i].no)||(s.r[x].no&s.r[i].yes))continue;
   State t=s;
   if(t.merge(i,x))dfs(t);
 }
 if(s.count<lim){
   State t=s;t.count++;t.r[x].fixed=true;
   dfs(t);
 }
}
int main(){
 State s={};
 for(int i=0;i<64;i++){
   s.p[i]=i;orderBy[i]=i;
   for(int j=0;j<2;j++){
     int f=j?8:1, a=i/f%8;
     if(a==0||a==7)s.r[i].yes|=1<<j;
     if(a==1||a==6)s.r[i].no|=1<<j;
     if(a==0)s.r[i].yes|=4<<j;
     if(a==1||a==2||a==3)s.r[i].no|=4<<j;
     for(int e=0;e<4;e++){
       int z=edge[a][e];
       s.r[i].out[4*j+e]=z<0?-1:i+f*(z-a);
       if(z>=0)score[i]+=4;
     }
     if(a==1)score[i]+=2;
   }
 }
 stable_sort(orderBy,orderBy+64,[](int i,int j){return score[i]>score[j];});
 dfs(s);
 for(int k=0;k<=12;k++){
   int l=13;long long total=0;
   for(int i=0;i<=k;i++)if(hist[k][i]){total+=hist[k][i];l=min(l,i);}
   if(total)printf("%d %lld %d\n",k,total,l);
 }
}
