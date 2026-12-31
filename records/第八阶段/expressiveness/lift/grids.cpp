// Quotients of the product of two exact origin axes. Only the eight retained
// local classes are used. All branches are finite, with an optional node cap.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using Word=uint64_t;
inline Word bit(int v){return Word(1)<<v;}
inline int take(Word&w){int i=__builtin_ctzll(w);w&=w-1;return i;}
#ifdef SYNCHRONOUS_Z
// empty,b,d,da,db,dc,dab=dba,dbc
const int S[8][4]={{-1,1,-1,2},{-1,-1,-1,-1},{3,4,5,-1},{-1,6,-1,-1},
 {6,-1,7,-1},{-1,-1,-1,-1},{-1,-1,-1,-1},{-1,-1,-1,-1}};
#else
const int S[8][4]={{-1,1,3,2},{-1,-1,-1,-1},{4,-1,-1,-1},{5,6,-1,-1},
 {-1,-1,-1,-1},{-1,7,-1,-1},{7,-1,-1,-1},{-1,-1,-1,-1}};
#endif
struct Axis{
 char s[10]; int n,conflict[8],step[8][4];
 void read(){
   if(scanf("%8s%d",s,&n)!=2 || n<1 || n>8)exit(3);
   for(int i=0;i<n;i++)if(scanf("%d",&conflict[i])!=1)exit(3);
   memset(step,-1,sizeof(step));
   for(int h=0;h<8;h++)for(int l=0;l<4;l++)if(S[h][l]>=0){
     int&v=step[s[h]-48][l], q=s[S[h][l]]-48;
     assert(v<0||v==q);v=q;
   }
 }
};
int n,cap,limit=8,mx[64];
uint64_t calls=0,leaves=0,maxnodes=100000000;
bool witness=false;
Word axis0,axis1;
struct State {
 Word alive,keep;
 Word bad[64],members[64];
 int8_t next[64][8];
 bool join(int i,int j){
    if(i==j)return true;
    if((bad[i]&bit(j)) || ((keep&bit(i))&&(keep&bit(j))))return false;
    if((keep&bit(j))||(!(keep&bit(i)) && i>j))swap(i,j);
    if(((members[i]&axis0)&&(members[j]&axis0))||
       ((members[i]&axis1)&&(members[j]&axis1)))return false;
    alive^=bit(j);
    members[i]|=members[j];
    bad[i]|=bad[j];
    for(Word w=alive;w;){
       int k=take(w);
       if(bad[k]&bit(j))bad[k]=(bad[k]^bit(j))|bit(i);
       for(auto &v:next[k])if(v==j)v=i;
    }
    for(int l=0;l<8;l++){
       int y=next[j][l];if(y<0)continue;
       if(y==j)y=i;
       int x=next[i][l];
       if(x<0){next[i][l]=y;continue;}
       if(x==y)continue;
       // Copy remaining targets before recursing. Representatives may move.
       for(int h=l;h<8;h++)if(next[j][h]>=0){
          int goal=find(next[j][h]);
          i=find(i);
          int z=next[i][h];
          if(z<0)next[i][h]=goal;
          else if(!join(z,goal))return false;
       }
       return true;
    }
    return true;
 }
 int find(int a)const{
    if(alive&bit(a))return a;
    for(Word w=alive;w;){
       int k=take(w);
       if(members[k]&bit(a))return k;
    }
    abort();
 }
 bool clique(Word cand,int goal)const{
    if(goal<=0)return true;
#ifdef SYNCHRONOUS_Z
    if(__builtin_popcountll(cand)<goal)return false;
    // Cover part of cand by goal-1 independent sets. A goal-clique
    // needs one of the remaining vertices.
    Word left=cand;
    for(int c=1;c<goal;++c){
       Word row=left;
       while(row){int i=take(row);left&=~bit(i);row&=~bad[i];}
       if(!left)return false;
    }
    while(left){
       int i=take(left);cand&=~bit(i);
       if(clique(cand&bad[i],goal-1))return true;
    }
#else
    while(__builtin_popcountll(cand)>=goal){
       int i=take(cand);
       if(clique(cand&bad[i],goal-1))return true;
    }
#endif
    return false;
 }
 // If two different frozen contexts could coalesce on i,j, all
 // transitions forced by that identification must remain consistent.
 bool conflict(int i,int j)const{
    int rep[128],step[128][8],stack[1024][2],used=1;
    Word flags[128],forbid[128];
    for(Word w=alive;w;){
       int a=take(w);
       for(int shift: {0,64}){
          rep[a+shift]=a+shift;flags[a+shift]=bit(a);forbid[a+shift]=bad[a];
          for(int l=0;l<8;l++)step[a+shift][l]=next[a][l]<0?-1:next[a][l]+shift;
       }
    }
    stack[0][0]=i;stack[0][1]=j+64;
    while(used){
       --used;
       int a=stack[used][0],b=stack[used][1];
       while(rep[a]!=a)a=rep[a];
       while(rep[b]!=b)b=rep[b];
       if(a==b)continue;
       if(forbid[a]&flags[b])return true;
       rep[b]=a;flags[a]|=flags[b];forbid[a]|=forbid[b];
       for(int l=0;l<8;l++)if(step[b][l]>=0){
          if(step[a][l]<0)step[a][l]=step[b][l];
          else{
             assert(used<1024);
             stack[used][0]=step[a][l];stack[used++][1]=step[b][l];
          }
       }
    }
    return false;
 }
 bool stronger(){
    for(Word w=alive;w;){
       int i=take(w);
       for(Word z=w&~bad[i];z;){
          int j=take(z);
          if(conflict(i,j)){bad[i]|=bit(j);bad[j]|=bit(i);}
       }
    }
    return clique(alive,limit+1);
 }
 bool prune(){
    bool changed=true;
    while(changed){
       changed=false;
       for(Word w=alive;w;){
          int i=take(w);
          for(Word z=w&~bad[i];z;){
             int j=take(z);
             for(int l=0;l<8;l++){
                int x=next[i][l],y=next[j][l];
                if(x>=0 && y>=0 && (bad[x]&bit(y))){
                   bad[i]|=bit(j);bad[j]|=bit(i);changed=true;break;
                }
             }
          }
       }
    }
    return clique(alive,limit+1);
 }
 void solve(){
    if(++calls>maxnodes){printf("UNKNOWN nodes=%llu\n",(unsigned long long)calls);exit(2);}
    if(prune())return;
    if(witness)return;
    Word free=alive&~keep;
    if(!free){
       if(stronger())return;
       ++leaves;
       printf("CANDIDATE cap=%d rank=%d ",cap,__builtin_popcountll(keep));
       for(int i=0;i<n;i++)printf("%02d",find(i));
       puts("");witness=true;
       return;
    }
    int best=-1,score=-10000;
    for(Word w=free;w;){
       int i=take(w);
       int val=4*__builtin_popcountll(bad[i]&keep)+__builtin_popcountll(bad[i])+mx[i];
       if(val>score){best=i;score=val;}
    }
    for(Word w=keep&~bad[best];w && !witness;){
       int i=take(w);
       State child=*this;
       if(child.join(i,best))child.solve();
    }
    if(__builtin_popcountll(keep)<cap && !witness){
       keep|=bit(best);
       solve();
    }
 }
 void init(Axis a, Axis b){
    n=a.n*b.n;alive=~Word(0)>>(64-n);keep=0;
    axis0=axis1=0;
    memset(next,-1,sizeof(next));
    for(int x=0;x<n;x++){
      members[x]=bit(x);bad[x]=0;
      int p=x%a.n,q=x/a.n;
      if(p==0)axis1|=bit(x);
      if(q==0)axis0|=bit(x);
      for(int y=0;y<n;y++)if((a.conflict[p]&bit(y%a.n))||(b.conflict[q]&bit(y/a.n)))bad[x]|=bit(y);
      for(int l=0;l<4;l++){
        if(a.step[p][l]>=0)next[x][l]=q*a.n+a.step[p][l];
        if(b.step[q][l]>=0)next[x][4+l]=p+a.n*b.step[q][l];
      }
      mx[x]=(p==0||q==0)?60:0;
      for(auto v:next[x])if(v>=0)mx[x]+=12;
    }
    keep=axis0;
 }
};

int main(int argc,char**argv){
 cap=argc>=2?atoi(argv[1]):13;
 if(argc>=3)limit=atoi(argv[2]);
 if(argc>=4)maxnodes=strtoull(argv[3],nullptr,10);
 int size;
 if(scanf("%d",&size)!=1 || size<=0 || size>500)return 3;
 vector<Axis> a(size);for(auto&b:a)b.read();
 int count=0;
 for(int i=0;i<size;i++)for(int j=i;j<size;j++){
    State root{};root.init(a[i],a[j]);
    root.solve();++count;
    if(witness){printf("axes %s %s nodes=%llu\n",a[i].s,a[j].s,(unsigned long long)calls);return 4;}
 }
 printf("DONE cap=%d clique<=%d cases=%d nodes=%llu\n",cap,limit,count,(unsigned long long)calls);
}
