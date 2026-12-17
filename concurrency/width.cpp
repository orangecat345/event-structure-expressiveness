// Reduced histories as in face.cpp. Each tuple is one swap class.
// Search actions by their source code and event, without forcing interleavings to converge.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <cstdint>
using namespace std;
using Mask=uint32_t;
constexpr int L=32,V=512,A=12;
int n,k,w,N,actions;
int edge[8][4]={{-1,1,3,2},{-1,-1,-1,-1},{4,-1,-1,-1},{5,6,-1,-1},
{-1,-1,-1,-1},{-1,7,-1,-1},{7,-1,-1,-1},{-1,-1,-1,-1}};
int deg[V],act[V][A],to[V][A],yes[V],no[V];
struct Key{int pos=0,neg=0,assigned=-1;vector<int> next;};
Key key[L*A];int pos[L],neg[L],countQ[V];
Mask seen[V];
int trail[V*L],top=0;
uint64_t nodes,limit;
int savedP[V*L],savedB[V*L],savedY[V*L][A],savedN[V*L][A];
bool add(int q,int c){
 if((seen[q]>>c)&1)return true;
 if((yes[q]&neg[c])||(no[q]&pos[c])||countQ[q]>=w)return false;
 seen[q]|=1u<<c;countQ[q]++;trail[top++]=q*L+c;
 savedP[top-1]=pos[c];savedB[top-1]=neg[c];
 pos[c]|=yes[q];neg[c]|=no[q];
 for(int j=0;j<deg[q];j++){
   Key& z=key[c*A+act[q][j]];
   int t=to[q][j];
   savedY[top-1][j]=z.pos;savedN[top-1][j]=z.neg;
   z.next.push_back(t);z.pos|=yes[t];z.neg|=no[t];
 }
 for(int j=0;j<deg[q];j++){
   Key& z=key[c*A+act[q][j]];
   if((z.pos&z.neg)||(z.assigned>=0&&!add(to[q][j],z.assigned)))return false;
 }
 return true;
}

void rollback(int t){
 while(top>t){int r=trail[--top],c=r%L,q=r/L;
   pos[c]=savedP[top];neg[c]=savedB[top];
   seen[q]^=1u<<c;countQ[q]--;
   for(int j=0;j<deg[q];j++){
     Key& z=key[c*A+act[q][j]];z.next.pop_back();
     z.pos=savedY[top][j];z.neg=savedN[top][j];
   }
 }
}
bool search(int used){
 if(++nodes>limit){printf("UNKNOWN\n");exit(2);}
 int best=-1;Mask choose=0;long score=1L<<30;
 for(int c=0;c<used;c++)for(int i=0;i<actions;i++){
   int a=c*A+i;Key& z=key[a];
   if(z.next.empty()||z.assigned>=0)continue;
   Mask m=(1u<<min(k,used+1))-1;
   for(int d=0;d<used;d++)if((z.pos&neg[d])||(z.neg&pos[d]))m&=~(1u<<d);
   for(int t:z.next)if(countQ[t]>=w)m&=seen[t];
   if(!m)return false;
   long cost=__builtin_popcount(m)*100000-__builtin_popcount(z.pos|z.neg)*1000-int(z.next.size());
   if(cost<score){best=a;choose=m;score=cost;}
 }
 if(best<0)return true;
 auto& z=key[best];
 while(choose){
   int d=__builtin_ctz(choose);choose&=choose-1;
   int prev=top;z.assigned=d;
   bool ok=true;
   int sz=z.next.size();
   for(int j=0;j<sz;j++)if(!add(z.next[j],d)){ok=false;break;}
   if(ok&&search(max(used,d+1)))return true;
   rollback(prev);z.assigned=-1;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=5)return 3;
 n=atoi(argv[1]);k=atoi(argv[2]);w=atoi(argv[3]);limit=strtoull(argv[4],0,10);
 if(n<1||n>3||k<1||k>30||w<1)return 3;
 N=1<<(3*n);actions=4*n;
 for(int i=0;i<N;i++)for(int j=0;j<n;j++){
   int f=1<<(3*j),q=i/f%8;
   if(q==0||q==4)yes[i]|=1<<j;
   if(q==1||q==2)no[i]|=1<<j;
   if(q==0)yes[i]|=1<<(j+n);
   if(q==1||q==3||q==6)no[i]|=1<<(j+n);
   for(int a=0;a<4;a++)if(edge[q][a]>=0){
     int p=deg[i]++;act[i][p]=4*j+a;to[i][p]=i+f*(edge[q][a]-q);
   }
 }
 bool ok=add(0,0)&&search(1);
 printf("%d %d %d %d %llu\n",n,k,w,ok,(unsigned long long)nodes);
 if(ok){
   for(int c=0;c<k;c++){
      for(int j=0;j<actions;j++)printf("%d ",key[c*A+j].assigned);
      puts("");
   }
 }
}
