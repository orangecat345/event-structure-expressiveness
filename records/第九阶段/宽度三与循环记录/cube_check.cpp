// MITNC-1.0. Independent integer proof check. No data files, no solver.
// Runs the branch bound backwards in column order, unlike prices.py.
// For each column enumerate all possible groupings of its required planes.
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <map>
#include <stdexcept>
#include <numeric>
using namespace std;
namespace {
using Vec=array<int,8>;
using Field=array<int,256>;
void require(bool b){if(!b)throw runtime_error("integer certificate rejected");}
int bit(int i){return 1<<i;}
int pop(int m){int t=0;for(;m;m&=m-1)++t;return t;}
int adj(int m){
    int e=0;
    for(int i=0;i<8;++i)for(int j=i+1;j<8;++j)if((m&bit(i))&&(m&bit(j))&&pop(i^j)==1)++e;
    return e;
}
int plane(int a,int b){
    int m=0; for(int u=0;u<8;++u)if((u>>a&1)==b)m|=bit(u);
    return m;
}
int panelFee(int forbidden, Vec line, int n){
    // A valid collection may use any subsets of the eight corners.
    // Shrink each code to the union of its assigned witness planes.
    int ok[64]={},cover[64]={},price[64]={};
    for(int m=1;m<bit(n);++m){
        int j=0;while(!(m&bit(j)))++j;
        int u=cover[m]=cover[m^bit(j)]|line[j];
        bool good=!(u&forbidden);
        for(int a=0;a<3;++a) if(!(u&plane(a,1))||!(u&plane(a,0)))good=true;
        ok[m]=good;
        price[m]=9;
        for(int k=m;k;k=(k-1)&m)if(ok[k])price[m]=min(price[m],price[m^k]+1);
    }
    require(price[bit(n)-1]<=n);return price[bit(n)-1]-1;
}
Field costs(){
    Field C{};
    map<pair<int,int>,int> memo;
    for(int i=0;i<125;++i){
        int z=i,legal=255,n=0,kind=0;Vec planes{};
        // 0 low T, 1 high T, 2,3 single low, 4 dual.
        for(int a=0;a<3;++a,z/=5){
            int r=z%5;
            if(r!=4)legal&=plane(a,r==1);
            if(r<2)planes[n++]=plane(a,r==0);
            else {planes[n++]=plane(a,0);planes[n++]=plane(a,1);}
            kind=kind*4+(r>2?r-1:r);
        }
        // The local coordinates here are raw routes, so the terminal's
        // *other* value marks the private anchor.
        for(int v=0;v<256;++v){
            auto key=make_pair(kind,legal&v);
            if(!memo.count(key))memo[key]=panelFee(legal&v,planes,n);
            C[v]+=memo[key];
        }
    }
    return C;
}
int neutral(const Vec& F){
    int n=0;
    // Other two blocks are specified by normalized side and low-only,
    // high-only or both. The low-only case has multiplicity three.
    for(int i=1;i<8;i*=2){
        int j=(i==1?2:1),k=7-i-j;
        for(int x:{0,i})for(int p:{0,j})for(int q:{0,k})
            for(int r=1;r<4;++r)for(int s=1;s<4;++s){
                int signs=0;
                for(int c=0;c<2;++c)if(r&bit(c))for(int d=0;d<2;++d)if(s&bit(d)){
                    int u=c*j+d*k;
                    int endpoints=x^p^q^u;
                    if(F[endpoints]&bit(u))signs|=1;
                    if(F[endpoints]&bit(u^i))signs|=2;
                }
                if(signs==3)n+=(r==1?3:1)*(s==1?3:1);
            }
    }
    return n;
}
const Field C=costs();
struct Proof{
    int r,d,z,rate,target;array<int,4> p;
    int cap=0,minimum=10000;
    long long visited=0,leaves=0;
    array<array<Field,8>,9> lower{};
    vector<pair<int,int>> choices{};
    Vec row{},col{};
    int mass(int m){
        int t=0;for(int v=0;v<8;++v)if(m&bit(v))t+=p[pop(v)];
        return t;
    }
    void dfs(int k,int spent){
        ++visited;
        int rem=spent;
        for(int x=0;x<8;++x)rem+=lower[k][x][row[x]];
        if(rem>=cap)return;
        if(k==8){
            ++leaves;
            int val=neutral(row);
            for(int i=0;i<8;++i)val+=C[col[i]]+rate*adj(row[i]);
            require(val>=target);
            minimum=min(minimum,val);
            return;
        }
        int s=7-k;
        for(auto [cost,m]:choices){
            if(spent+cost>=cap)break;
            col[s]=m;
            for(int u=0;u<8;++u)if(m&bit(u))row[u^s]^=bit(u);
            dfs(k+1,spent+cost);
            for(int u=0;u<8;++u)if(m&bit(u))row[u^s]^=bit(u);
        }
    }
    void run(){
        cap=d*target-8*z;
        for(auto &a:lower)for(auto &b:a)b.fill(100000);
        for(int m=0;m<256;++m){
            int c=d*C[m]-mass(m); require(c>=0);
            if(c<cap)choices.emplace_back(c,m);
            if(pop(m)!=r)continue;
            int t=mass(m)+rate*d*adj(m)-z;
            require(t>=0);
            for(int x=0;x<8;++x){
                int v=0;
                for(int k=0;k<=8;++k){
                    if(k)v|=m&bit((8-k)^x);
                    auto& a=lower[k][x][v];a=min(a,t);
                }
            }
        }
        sort(choices.begin(),choices.end());
        if(cap>0)dfs(0,0);
        cout<<"{\"width\":"<<8-r<<",\"target\":"<<target+125000<<",\"visited\":"<<visited
            <<",\"leaves\":"<<leaves<<",\"minimum_after_neutral\":"<<(leaves?minimum:-1)<<"}\n";
    }
};
}
int main(){
    Proof{1,1,12,26,96,{12,12,12,12}}.run();
    Proof{2,5,256,22,418,{225,225,128,31}}.run();
    Proof{3,6,480,22,692,{206,231,160,18}}.run();
    Proof{4,6,897,26,1196,{486,293,137,18}}.run();
}
