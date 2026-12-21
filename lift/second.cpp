// Independent quotient enumeration. Construct the eight row machine directly
// from words, then generate one- and two-coordinate partitions. Rebuild all
// constraints from representatives after a merge. No input from grids.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
using namespace std;
using Bits=uint64_t;
Bits mark(int i){return Bits(1)<<i;}
const int N=64;
int pop(Bits& b){int a=__builtin_ctzll(b);b&=b-1;return a;}
int src[8][4],yes[8],no[8];
#ifdef SYNCHRONOUS_Z
const string W[8]={"","b","d","da","db","dc","dab","dbc"};
const int anchors=3, survivors=7;
#else
const string W[8]={"","b","d","c","da","ca","cb","cab"};
const int anchors=2, survivors=38;
#endif
void rules(){
 for(int i=0;i<8;i++)for(int j=0;j<4;j++){
   char e='a'+j;
   string a=W[i]+e;
   if(a=="cba")a="cab";
   if(anchors==3 && a=="dba")a="dab";
   int k=find(W,W+8,a)-W;
   src[i][j]=k==8?-1:k;
   if(W[i].find(e)!=string::npos)continue;
   if(anchors==3||e=='c'|| (e=='d'&&W[i].find('a')==string::npos)){
     int& code=(k<8||(anchors==2&&a=="dac"))?yes[i]:no[i];
     code|=1<<j;
   }
 }
}
struct Machine {
 int n,arity,p[N],m[N],dst[N][8];
 Bits known[N];
 void init(int sz,int k){
   n=sz; arity=k;
   for(int i=0;i<n;++i){
     p[i]=m[i]=0;
     known[i]=0;
     for(int e=0;e<arity;++e)dst[i][e]=-1;
   }
 }
 bool join(int i,int j,int* rep)const{
    // Collapse just one pair and recompute closure by scanning the whole
    // diagram. A label always points directly at its current representative.
    auto unite=[&](int a,int b){
       int x=rep[a],y=rep[b];
       if(x==y)return false;
       if(x>y)swap(x,y);
       for(int v=0;v<n;v++)if(rep[v]==y)rep[v]=x;
       return true;
    };
    unite(i,j);
    bool dirty=true;
    while(dirty){
      int acts[N][8];
      for(int v=0;v<n;v++)if(rep[v]==v)
        for(int e=0;e<arity;e++)acts[v][e]=-1;
      dirty=false;
      for(int v=0;v<n && !dirty;v++){
        for(int e=0;e<arity;e++)if(dst[v][e]>=0){
           int& t=acts[rep[v]][e], b=dst[v][e];
           if(t<0)t=b;
           else if(unite(t,b)){dirty=true;break;}
        }
      }
    }
    return true;
 }
 // Test agreement between two disjoint copies by unifying successors.
 // Only original guard inconsistencies are used in this check.
 bool impossible(int i,int j)const{
    struct Block{int link,allow,deny,f[8];} a[128];
    int items=n*2;
    for(int u=0;u<items;u++){
      a[u].link=u;
      int h=u%n;
      a[u].allow=p[h];a[u].deny=m[h];
      for(int e=0;e<arity;e++)
        a[u].f[e]=dst[h][e]<0?-1:dst[h][e]+u-h;
    }
    int todo[1024],t=0;
    todo[t++]=(i<<8)|(j+n);
    while(t){
      int q=todo[--t],x=q>>8,y=q&255;
      while(a[x].link!=x)x=a[x].link;
      while(a[y].link!=y)y=a[y].link;
      if(x==y)continue;
      if((a[x].allow&a[y].deny)||(a[y].allow&a[x].deny))return true;
      a[x].allow|=a[y].allow;a[x].deny|=a[y].deny;
      a[y].link=x;
      for(int e=0;e<arity;e++){
        int u=a[x].f[e],v=a[y].f[e];
        if(u<0)a[x].f[e]=v;
        else if(v>=0&&u!=v){
          assert(t<1024);
          todo[t++]=(u<<8)|v;
        }
      }
    }
    return false;
 }
 bool large(int cap,Bits* adj)const{
    auto rec=[&](auto&& self,Bits c,int need)->bool{
       if(need<=0)return true;
#ifdef SYNCHRONOUS_Z
       if(need>=4){
          // Greedy vertex colouring supplies only an upper bound.
          // The ordinary clique branching below is unchanged.
          Bits palette[N]={};
          int count=0;
          for(Bits rest=c;rest;){
             int v=63-__builtin_clzll(rest);
             rest&=~mark(v);
             int j=0;
             while(j<count && (palette[j]&adj[v]))++j;
             palette[j]|=mark(v);
             if(j==count)++count;
             if(count>=need)break;
          }
          if(count<need)return false;
       }
#endif
       while(__builtin_popcountll(c)>=need){
          int a=63-__builtin_clzll(c);c-=mark(a);
          if(self(self,c&adj[a],need-1))return true;
       }
       return false;
    };
    return rec(rec,~Bits(0)>>(64-n),cap+1);
 }
 bool large(int cap)const{
    Bits adj[N]={};
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(impossible(i,j)){
       adj[i]|=mark(j);adj[j]|=mark(i);
    }
    return large(cap,adj);
 }
};
struct Axis{
 int n,q[8];
 Machine g;
};
vector<Axis> axes;
int one[9],weak[9];
void axis(int* a,int i,int k){
 if(i<8){
   for(int z=0;z<=k;z++){a[i]=z;axis(a,i+1,max(z+1,k));}
   return;
 }
 Axis t{};
 t.n=k;t.g.init(k,4);copy(a,a+8,t.q);
 for(int x=0;x<8;x++){
    int v=a[x];t.g.p[v]|=yes[x];t.g.m[v]|=no[x];
    if(t.g.p[v]&t.g.m[v])return;
    for(int e=0;e<4;e++)if(src[x][e]>=0){
       int& q=t.g.dst[v][e],b=a[src[x][e]];
       if(q>=0&&q!=b)return;
       q=b;
    }
 }
 ++one[k];
 if(t.g.large(anchors))return;
 ++weak[k];axes.push_back(t);
}
Machine grid;
int limit,rankcap,width,height;
uint64_t calls,maxcalls=200000000;
int weights[N];
Bits pins,axis1,axis2;

bool verify(int* rep,Bits fixed){
 int a[N],b[N];Bits subset[N];
 for(int i=0;i<grid.n;i++){
   if(rep[i]==i){a[i]=b[i]=0;subset[i]=0;}
   int r=rep[i];
   a[r]|=grid.p[i];b[r]|=grid.m[i];
   if(a[r]&b[r])return false;
   if((fixed&mark(i))&&(subset[r]&fixed))return false;
   if((axis1&mark(i))&&(subset[r]&axis1))return false;
   if((axis2&mark(i))&&(subset[r]&axis2))return false;
   subset[r]|=mark(i);
 }
 return true;
}

bool search(int* rep,Bits fixed){
 if(++calls>maxcalls){printf("UNKNOWN\n");exit(2);}
 int ids[N],old[N],cnt=0;
 Bits selected=0;
 for(int i=0;i<grid.n;++i){
    if(rep[i]==i){old[cnt]=i;ids[i]=cnt++;}
    else ids[i]=ids[rep[i]];
    if(fixed&mark(i))selected|=mark(ids[i]);
 }
 Machine h;h.init(cnt,8);
 for(int i=0;i<grid.n;i++){
   int r=ids[i];
   h.p[r]|=grid.p[i];h.m[r]|=grid.m[i];
   for(int e=0;e<8;e++)if(grid.dst[i][e]>=0)h.dst[r][e]=ids[grid.dst[i][e]];
 }
 // Ordinary guard conflicts propagated backwards.
 for(int i=0;i<cnt;i++)for(int j=0;j<i;++j){
    if((h.p[i]&h.m[j])||(h.p[j]&h.m[i])){h.known[i]|=mark(j);h.known[j]|=mark(i);}
 }
 bool more=true;
 while(more){
   more=false;
   for(int i=1;i<cnt;i++){
     for(Bits bits=(mark(i)-1)&~h.known[i];bits;){
       int j=pop(bits);
       for(int e=0;e<8;e++){
          int x=h.dst[i][e],y=h.dst[j][e];
          if(x>=0&&y>=0&&(h.known[x]&mark(y))){
             h.known[i]|=mark(j);h.known[j]|=mark(i);more=true;break;
          }
       }
     }
   }
 }
 if(h.large(limit,h.known))return false;
 Bits todo=(~Bits(0)>>(64-cnt))&~selected;
 if(!todo){
    if(h.large(limit))return false;
    printf("WITNESS rank=%d ",cnt);
    for(int i=0;i<grid.n;++i)printf("%02d",ids[i]);
    puts("");
    return true;
 }
 int best=-1,score=-1000;
 while(todo){
    int v=pop(todo);
    int w=weights[old[v]]+__builtin_popcountll(h.known[v]&selected);
    if(w>=score){best=v;score=w;}
 }
 int x=old[best];
 if(__builtin_popcountll(selected)<rankcap && search(rep,fixed|mark(x)))return true;
 Bits choices=selected&~h.known[best];
 while(choices){
    int y=old[pop(choices)],newrep[N];
    copy(rep,rep+grid.n,newrep);
    grid.join(x,y,newrep);
    if(verify(newrep,fixed)&&search(newrep,fixed))return true;
 }
 return false;
}

void check(int i,int j){
 const auto& a=axes[i].g;
 const auto& b=axes[j].g;
 width=a.n;height=b.n;
 grid.init(width*height,8);
 int rep[N];
 pins=axis1=axis2=0;
 for(int x=0;x<width;x++)for(int y=0;y<height;y++){
    int k=x*height+y;
    rep[k]=k;
    if(y==0)axis1|=mark(k);
    if(x==0)axis2|=mark(k);
    grid.p[k]=a.p[x]|(b.p[y]<<4);
    grid.m[k]=a.m[x]|(b.m[y]<<4);
    weights[k]=!x||!y?200:0;
    for(int e=0;e<4;e++){
       if(a.dst[x][e]>=0)grid.dst[k][e]=a.dst[x][e]*height+y;
       if(b.dst[y][e]>=0)grid.dst[k][4+e]=x*height+b.dst[y][e];
    }
    for(int e=0;e<8;e++)if(grid.dst[k][e]>=0)weights[k]+=20;
 }
 pins=axis2;
 if(search(rep,pins)){
    printf("axes ");
    for(int v:axes[i].q)printf("%d",v);
    printf(" ");
    for(int v:axes[j].q)printf("%d",v);
    puts("");exit(4);
 }
}
int main(int argc,char**argv){
 rules();
 int raw[8];axis(raw,0,0);
 printf("single axis");
 for(int i=3;i<=8;++i)printf(" %d/%d",one[i],weak[i]);
 puts("");fflush(stdout);
 if(axes.size()!=survivors)return 3;
 if(argc>=4)maxcalls=strtoull(argv[3],nullptr,10);
 for(int t=(anchors+1)*(anchors+1)-1;t>=anchors*anchors;t--){
    if(argc>=3 && t!=atoi(argv[2]))continue;
    limit=t;rankcap=argc>=2?atoi(argv[1]):3*(anchors+1)*(anchors+1)-1-2*t;calls=0;
    if(anchors==3 && rankcap==36)reverse(axes.begin(),axes.end());
    int count=0;
    for(int i=int(axes.size())-1;i>=0;i--)for(int j=i;j>=0;j--){check(i,j);++count;}
    printf("DONE cap=%d clique<=%d cases=%d nodes=%llu\n",rankcap,limit,count,(unsigned long long)calls);fflush(stdout);
 }
}
