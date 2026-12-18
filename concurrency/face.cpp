// Exhaustive bounded search for the four-event system. Build with -O3 -std=c++17.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cstdint>
using namespace std;
constexpr int N=2, V=64;
#ifdef PROFILE14
constexpr int K=14;
#else
constexpr int K=12;
#endif
int slot[8][4]={{-1,1,3,2},{-1,-1,-1,-1},{4,-1,-1,-1},{5,6,-1,-1},
{-1,-1,-1,-1},{-1,7,-1,-1},{7,-1,-1,-1},{-1,-1,-1,-1}};
// epsilon,b,d,c,da,ca,cb,cab (drop dac, an unconstrained terminal)
int pos[V],neg[V],nxt[V][8],deg[V],ord[V],label[V],cls[K],taken[K],u[K][8];
unsigned long long calls=0,cap;
struct Undo { int *p,v; } logg[50000];
int top=0;
void put(int& a, int v){if(a!=v)logg[top++]={&a,a},a=v;}
void undo(int s){while(top>s){auto h=logg[--top]; *h.p=h.v;}}
bool mark(int x,int c){
 if(label[x]>=0)return label[x]==c;
 if((pos[x]&taken[c])||(neg[x]&cls[c]))return false;
 put(label[x],c);put(cls[c],cls[c]|pos[x]);put(taken[c],taken[c]|neg[x]);
 for(int j=0;j<8;++j)if(nxt[x][j]>=0){
   int v=nxt[x][j],r=u[c][j];
   if(r<0)put(u[c][j],v);
   else if(label[r]>=0 && !mark(v,label[r]))return false;
   else if(label[v]>=0 && !mark(r,label[v]))return false;
 }
 return true;
}

// Close guard conflicts backwards under common labeled successors,
// then test whether the clique number is at most colors.
bool smallClique(int k,int colors) {
 unsigned bad[K]={};
 int g[K][8]={};
 for(int i=0;i<k;i++){
  for(int j=0;j<k;j++)if((cls[i]&taken[j])||(cls[j]&taken[i]))bad[i]|=1<<j;
  for(int e=0;e<8;e++)if(u[i][e]>=0)g[i][e]=label[u[i][e]]+1;
 }
 bool changed=true;
 while(changed){
  changed=false;
  for(int i=0;i<k;i++)for(int j=0;j<i;j++)if(!(bad[i]>>j&1))
    for(int e=0;e<8;e++)if(g[i][e]&&g[j][e]&&(bad[g[i][e]-1]>>(g[j][e]-1)&1)){
      changed=true;bad[i]|=1<<j;bad[j]|=1<<i;break;
    }
 }
 auto rec=[&](auto&& self,unsigned mask,int goal)->bool{
   if(!goal)return true;
   while(__builtin_popcount(mask)>=goal){
    int i=__builtin_ctz(mask);mask&=mask-1;
    if(self(self,mask&bad[i],goal-1))return true;
   }
   return false;
 };
 return !rec(rec,(1u<<k)-1,colors+1);
}
#ifdef PROFILE14
// Use tentative singleton vertices for every unlabelled point. Backward
// separation is sound even before forced equalities have been propagated.
bool partialClique(int k){
 int a[V]={},b[V]={},g[V][8]={},idx[V],m=k;
 uint64_t bad[V]={};
 for(int i=0;i<V;i++){
   int r=idx[i]=label[i]<0?m++:label[i];
   a[r]|=pos[i]; b[r]|=neg[i];
 }
 for(int i=0;i<V;i++)for(int l=0;l<8;l++)if(nxt[i][l]>=0)
   g[idx[i]][l]=1+idx[nxt[i][l]];
 for(int i=0;i<m;i++)for(int j=0;j<m;j++)
   if((a[i]&b[j])||(a[j]&b[i])) bad[i]|=1ULL<<j;
 bool changed=true;
 while(changed){
   changed=false;
   for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(!(bad[i]>>j&1))
    for(int l=0;l<8;l++)if(g[i][l]&&g[j][l]&&(bad[g[i][l]-1]>>(g[j][l]-1)&1)){
      changed=true;bad[i]|=1ULL<<j;bad[j]|=1ULL<<i;break;
    }
 }
 // Any such clique survives all subsequent identifications.
 auto find=[&](auto&& self,uint64_t mask,int need)->bool{
   if(need==0)return true;
   while(__builtin_popcountll(mask)>=need){
     int v=__builtin_ctzll(mask);mask&=mask-1;
     if(self(self,mask&bad[v],need-1))return true;
   }
   return false;
 };
 return find(find,~uint64_t(0)>>(64-m),k==14?5:6);
}
#endif
unsigned long long cases[K+1]={}; int lo[K+1];
// Enumerate all codes up to renaming, adding a fresh label only at index used.
void go(int used){
 if(++calls>cap){printf("UNKNOWN at %llu nodes\n",cap);exit(2);}
#ifdef PROFILE14
 if(used>=5 && partialClique(used))return;
#endif
 int x=-1,few=100;unsigned mask=0;
 for(int k=0;k<V;k++){
  int i=ord[k];if(label[i]>=0)continue;
  unsigned options=0;
  for(int c=0;c<used;c++)if(!(pos[i]&taken[c])&&!(neg[i]&cls[c])){
    bool ok=true;
    for(int j=0;j<8;j++)if(nxt[i][j]>=0&&u[c][j]>=0){
      int r=u[c][j],v=nxt[i][j];
      if((label[r]>=0&&label[v]>=0&&label[r]!=label[v])||(pos[r]&neg[v])||(neg[r]&pos[v])){ok=false;break;}
    }
    if(ok)options|=1u<<c;
  }
  if(used<K)options|=1u<<used;
  int l=__builtin_popcount(options);
  if(l<few) {few=l;x=i;mask=options;if(!l)return;if(l==1)break;
#ifdef PROFILE14
      break; // Prefer high outdegree, to expose backward conflicts.
#endif
    }
 }
 if(x<0){
  cases[used]++;
  // Only the minimum clique size at each cardinality is needed.
  while(lo[used]>0 && smallClique(used,lo[used]-1))--lo[used];
  return;
 }
 while(mask){
  int p=top,c=__builtin_ctz(mask);mask&=mask-1;
  bool ok=mark(x,c);
  int before=-1;
  while(ok&&before!=top){before=top;
    for(int i=0;i<V&&ok;i++)if(label[i]>=0)for(int j=0;j<8;j++)if(nxt[i][j]>=0){
      int v=nxt[i][j],r=u[label[i]][j];
      if(label[v]>=0)ok=mark(r,label[v]);else if(label[r]>=0)ok=mark(v,label[r]);
      if(!ok)break;
    }
  }
  if(ok)go(max(used,c+1));
  undo(p);
 }
}
int main(int argc,char**argv){
 cap=argc>1?strtoull(argv[1],0,10):3000000;
 for(int i=0;i<=K;i++)lo[i]=i;
 for(auto &r:u)for(auto &i:r)i=-1;
 for(int i=0;i<V;i++){
  label[i]=-1;ord[i]=i;
  for(int j=0;j<N;j++){
   int t=1<<(3*j),q=i/t%8;
   // c allowed at epsilon,da; denied at b,d. d with a absent allowed at epsilon, denied b,c,cb.
   if(q==0||q==4)pos[i]|=1<<j;
   if(q==1||q==2)neg[i]|=1<<j;
   if(q==0)pos[i]|=1<<(j+N);
   if(q==1||q==3||q==6)neg[i]|=1<<(j+N);
   for(int a=0;a<4;a++){
    int d=slot[q][a];nxt[i][4*j+a]=d<0?-1:i+t*(d-q);
    if(d>=0)deg[i]++;
   }
  }
 }
 sort(ord,ord+V,[](int x,int y){return deg[x]>deg[y];});
 int m=0;
 for(int i=0;i<V;i++)if((i&~9)==0)if(!mark(i,m++))return 3;
 go(m);
 for(int i=0;i<=K;i++)if(cases[i]){
#ifdef PROFILE14
   printf("counterexample %d\n",i);return 4;
#else
   printf("%d %llu %d\n",i,cases[i],lo[i]);
   if(i<9||i+lo[i]<18)return 4;
#endif
 }
#ifdef PROFILE14
 printf("profile verified 13 6 14 5 nodes %llu\n",calls);
 return 0;
#else
 return cases[9]?0:5;
#endif
}
