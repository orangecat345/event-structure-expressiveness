// Necessary conditions for a low-cost three-coordinate table.
// Enumerate all ordered triples of relaxed origin-pair records.  Maintain
// upper bounds on sigma_i, the persistent ranks outside E_i and D_i.
// No hard-wired graph classes: the 64 target values are given as input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
using namespace std;
using V=array<int,3>;
struct Face{int p,e,u,v,x,y;};
constexpr int infinity=1000;
int mixed_rank(int m){
    if((m&6)==6)return 9;
    if(m&6)return 8;
    return m?7:6;
}
bool simultaneous(int a,int b){
    return a && b && ((a&b&7) || (a&7)==7 || (b&7)==7);
}
int mixed_cost(int p,int m,int score){
    if(p<mixed_rank(m))return infinity;
    if(p>=9)return 11;
    if(score<2)return 17;
    return p==8?13:15;
}
struct Check{
    const Face *f[3];  // row i describes axes j=i+1, k=i+2 modulo 3
    int W,K;
    V A[3]={},P[3]={}; // masks A[source][target], scores P[face][axis]
    V need{},low{},high{};
    bool init(const int *price){
        for(int i=0;i<3;i++){
            int j=(i+1)%3,k=(i+2)%3;
            A[j][k]=f[i]->u;A[k][j]=f[i]->v;
            P[i][j]=f[i]->x;P[i][k]=f[i]->y;
        }
        int g=0;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)g=2*g+!!(A[i][j]&8);
        K=price[g]-1-2*W;
        for(int i=0;i<3;i++){
            int j=(i+1)%3,k=(i+2)%3;
            int p=f[i]->p;
            if(f[i]->e+9+p>K)return false;
            if(((A[j][i]&7)==7 || (A[k][i]&7)==7) && W<3*p)return false;
            int a=A[i][j],b=A[i][k];
            need[i]=max({p,a?mixed_rank(A[j][k]):4,b?mixed_rank(A[k][j]):4,
                         simultaneous(a,b)?9:4});
            if(2*need[i]>W)return false;
            low[i]=2*max(P[j][i],P[k][i]);
            high[i]=W-p-need[i];
            if(high[i]<low[i])return false;
        }
        return true;
    }
    // Rank cap s, slice d (8), cab (4), or ca (0).  At ca we may
    // over-allow any nonempty mask.  No unidentified bit forces d.
    int cost(int i,int s,int bit)const{
        int j=(i+1)%3,k=(i+2)%3;
        int a=A[i][j],b=A[i][k],u=A[j][k],v=A[k][j];
        bool jmust=a&bit,kmust=b&bit;
        bool jmay=jmust || (bit!=8&&(a&16)) || (!bit&&a);
        bool kmay=kmust || (bit!=8&&(b&16)) || (!bit&&b);
        int x=high[j]-(bit==8?P[i][j]:0),y=high[k]-(bit==8?P[i][k]:0);
        int r=infinity;
        if(jmay&&kmay&&s>=9)r=min(x,y)<3?10:9;
        if(jmay&&!kmust)r=min(r,mixed_cost(s,u,x));
        if(kmay&&!jmust)r=min(r,mixed_cost(s,v,y));
        if(jmust||kmust||((u||v)&&s<=5))return r;
        static const int weak[3][7]={{25,25,21,21,18,15,12},
                                      {25,25,18,18,16,14,12},
                                      {25,25,17,17,14,12,12}};
        return min(r,weak[min(2,max(x,y))][min(6,s-4)]);
    }
    bool tighten(int i){
        int p=f[i]->p,e=f[i]->e,best=-1,r=low[i]/2;
        for(int q=p;2*q<=W-low[i];q++){
            int d=cost(i,q,8);
            if(d==infinity)continue;
            for(int t=max(q,need[i]);2*t<=W;t++){
                int cap=W-q-t;
                if(cap<low[i] || cap<=best)break;
                int b=cost(i,t,4),h=cost(i,t,0);
                int u=max({p,(b+1)/2,2*p-cap,(p+b-cap+1)/2,cap?0:h,3*r,9*r-2*cap});
                if(max({e,d,b,h})+d+u<=K){best=cap;break;}
            }
        }
        high[i]=min(high[i],best);
        return high[i]>=low[i];
    }
    bool survives(const int *price){
        if(!init(price))return false;
        for(;;){
            V before=high;
            for(int i=0;i<3;i++)if(!tighten(i))return false;
            if(high==before)return true;
        }
    }
};
int main(){
    int n;if(!(cin>>n)||n<1||n>10000)return 3;
    vector<Face> records(n);
    for(auto&f:records){
        if(!(cin>>f.p>>f.e>>f.u>>f.v>>f.x>>f.y)||f.p<4||f.p>8)return 3;
    }
    int target[64];
    for(int& z:target)if(!(cin>>z)||z<27||z>81)return 3;
    for(int w=12;w<=24;w++){
        vector<int> V;
        for(int i=0;i<n;i++){
            auto& f=records[i];
            if(f.p*2<=w && f.e+9+f.p<=80-2*w)V.push_back(i);
        }
        uint64_t count=0;
        for(int a:V)for(int b:V)for(int c:V){
            Check u{{&records[a],&records[b],&records[c]},w,0};
            if(u.survives(target)){
                printf("SURVIVOR %d %d %d %d\n",w,a,b,c);
                return 1;
            }
            ++count;
        }
        cout<<w<<" "<<V.size()<<" "<<count<<endl;
    }
}
