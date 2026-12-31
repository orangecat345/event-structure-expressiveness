// Independent standard-library check for the linked named-fork calculation.
// Compile with a C++17 compiler. Assertions remain enabled in release builds.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <map>
#include <stdexcept>
#include <vector>
#include <unordered_map>
using namespace std;
namespace {
void check(bool p) { if(!p) throw runtime_error("certificate check failed"); }
int bit(int u,int v) {return 1<<(2*u+v);}
int rev(int u) { return (u&9)|((u&2)<<1)|((u&4)>>1); }
int N(int x) {return (x&1)+((x>>1)&1)+((x>>2)&1)+((x>>3)&1);}
using Tri=array<int,3>;
using Sq=array<int,4>;
struct Vertex {
    bool seen=false;
    int possible=0;
    int accomplice[2]={0,0};
} base[16][16][16];
vector<int> neighbours[16][16];
vector<Tri> vectors3(){
    vector<Tri> ret;
    for(int a=-1;a<2;++a) for(int b=-1;b<2;++b) for(int c=-1;c<2;++c)
        if((!a||!b||!c) && (a==1||b==1||c==1)) ret.push_back({a,b,c});
    return ret;
}
int strong(Tri x,Tri y){
    int u=0;
    for(int i=0;i<3;++i) if(x[i]>=0 && y[i]>=0) u|=bit(x[i],y[i]);
    return u;
}
void vertices(){
    auto V=vectors3();
    check(V.size()==12);
    int count=0;
    for(auto x:V) for(auto y:V) for(auto z:V){
        int s=strong(x,y),t=strong(x,z),u=strong(y,z);
        auto& b=base[s][t][u];
        if(!b.seen){
            b.seen=true;
            neighbours[t][u].push_back(s);
            ++count;
        }
        for(int i=0;i<3;++i){
            if(x[i]>=0 && y[i]>=0 && z[i]>=0)
                b.accomplice[z[i]]|=bit(x[i],y[i]);
            for(int r=0;r<2;++r) for(int j=0;j<2;++j)
                if((x[i]==-1 || x[i]==r) && (y[i]==-1 || y[i]==j))
                    b.possible|=bit(r,j);
        }
    }
    check(count==236);
}
// For a fixed saturated XY edge, the two linked Z predecessor sides must
// have a surviving XY colour at both Z endpoints, one for each orientation.
bool link2(int a,int b,int c,int d,int e){
    auto& k=base[a][b][c];auto& m=base[a][d][e];
    return k.seen&&m.seen&&(N(a)<3 ||
         ((k.accomplice[0]&m.accomplice[0])&&(k.accomplice[1]&m.accomplice[1])));
}
struct Route{ int endpoint, sign, center; };
vector<Route> row[10];
void labels(){
    int n=0;
    // Different ordering than the Python checker, with both dual rows starting
    // from the source that takes the high branch.
    for(int i=0;i<2;++i) for(int s=0;s<2;++s) row[n++]={{i,i^s,0}};
    for(int i=0;i<2;++i) for(int j=0;j<2;++j) row[n++]={{i,i,0}};
    for(int i=0;i<2;++i) row[n++]={{i,i^1,0},{1-i,i^1,1}};
    check(n==10);
}
// For each pair of forbidden masks, colour the mandatory lines themselves.
// This enumerates equivalence relations on the chosen representatives.
int fee[2][2][16][16];
void prices(){
    for(int p:{0,1}) for(int q:{0,1})
    for(int f=0;f<=15;++f) for(int g=0;g<=15;++g){
        int& sol=fee[p][q][f][g];sol=5;
        vector<int> req{10,12};if(p)req.push_back(3);if(q)req.push_back(5);
        auto dfs=[&](auto&& self,int k,int n,Sq part)->void{
            if(n>=sol)return;
            if(k==int(req.size())){sol=n;return;}
            for(int i=0;i<=n;++i){
                int r=part[i]|req[k]; bool ok=true;
                for(int u=0;u<4;++u)if((1<<u)&r){
                    bool x=r&(1<<(u^2)),y=r&(1<<(u^1)),d=r&(1<<(u^3));
                    if((f&(1<<u)) && x && y)ok=false;
                    if((g&(1<<u)) && ((x&&y)||d))ok=false;
                }
                if(ok){auto a=part;a[i]=r;self(self,k+1,max(n,i+1),a);}
            }
        };
        dfs(dfs,0,0,{});
        check(sol>=1&&sol<=4);
        --sol;
    }
}
Sq turn(Sq x){return {rev(x[0]),rev(x[2]),rev(x[1]),rev(x[3])};}
struct Cost{
    int F=0,forward=0,back=0;
    int value()const{return 180*min(F,50)+40*(forward+back);}
    int price()const{return 111*F+19*min(F,50);}
    int lost[10]={},other[10]={},positive[10]={};
};
unordered_map<uint32_t,Cost> cache;
Cost bill(Sq a,Sq b,Sq c){
    uint32_t id=0;Sq w{};
    for(int i=0;i<4;++i){
        int j=i&2,k=(i&1)*2;
        w[i]=base[a[i]][b[j]][c[k]].possible &
             base[a[i]][b[j+1]][c[k+1]].possible;
        check((w[i]&a[i])==a[i]);
        id=id*256+(16*a[i]+w[i]);
    }
    auto it=cache.find(id);if(it!=cache.end())return it->second;
    Cost res;
    for(int i=0;i<10;++i) for(int j=0;j<10;++j){
        int x=0,y=0;
        for(auto g:row[i])for(auto h:row[j]){
            int idx=2*g.endpoint+h.endpoint;int r=bit(g.sign,h.sign);
            int p=bit(g.center,h.center);
            if(!(r&a[idx]))x|=p;
            if(!(r&w[idx]))y|=p;
        }
        if(!x)continue;
        res.F+=fee[i>=4][j>=4][x][y];
        if(fee[i>=4][j>=4][x][y])res.positive[i]|=1<<j;
        if(j>=4)res.lost[i]|=1<<j;
        if(i>=4)res.other[j]|=1<<i;
        res.forward+=j>=4;res.back+=i>=4;
    }
    cache[id]=res;
    return res;
}
int gain(const Cost& d,const int* x,const int* y){
    int ans=0;
    for(int i=0;i<10;++i)for(int j=0;j<10;++j)
        if(!(d.positive[i]&(1<<j)))ans+=__builtin_popcount(unsigned(x[i]|y[j]));
    return ans;
}
int solo(int p,int q){
    int ret=0;
    for(int i=4;i<10;++i)for(int u:{0,1}){
        bool miss=false;
        for(auto y:row[i])if(!((y.endpoint?q:p)&bit(u,y.sign)))miss=true;
        if(miss)ret+=(3-u);
    }
    return ret;
}
}
int main(int argc,char** argv){
    ofstream save;
    if(argc>1)save.open(argv[1]);
    int cutoff=argc>2?stoi(argv[2]):134;
    vertices();labels();prices();
    // The two XY end points are placed across the XZ and YZ rows.
    // No symmetry quotient, no randomization and no optimisation solver.
    map<Sq,vector<Sq>> possible;
    for(int x=1;x<15;++x)for(int y=1;y<15;++y)
    for(int u=1;u<15;++u)for(int v=1;v<15;++v)
    for(int a:neighbours[x][u])for(int c:neighbours[y][u]){
        if(!link2(u,rev(a),rev(x),rev(c),rev(y)))continue;
        for(int b:neighbours[x][v])for(int d:neighbours[y][v]){
            if(!link2(v,rev(b),rev(x),rev(d),rev(y)) ||
               !link2(x,a,rev(u),b,rev(v)) || !link2(y,c,rev(u),d,rev(v)))continue;
            possible[{a,b,c,d}].push_back({x,y,u,v});
        }
    }
    uint64_t cnt=0,nrow=0,npair=0,nmin=0;int best=10000000;
    int leastF=9999,leastD=9999,leastCap=9999;
    map<int,int> hist,special,better;
    for(auto& kv:possible){
        const Sq& a=kv.first;
        nrow+=kv.second.size();npair+=kv.second.size()*kv.second.size();
        for(auto g:kv.second){
            // Here a is the YZ table. There is a single X fork.
            Sq yx{g[0],g[0],g[1],g[1]},zx{g[2],g[2],g[3],g[3]};
            auto k=bill(a,yx,zx);
            ++special[43*min(k.F,50)+45*(solo(rev(g[0]),rev(g[1]))+solo(rev(g[2]),rev(g[3])))];
        }
        for(auto g:kv.second)for(auto h:kv.second){
            bool ok=true;
            for(int i=0;i<4;++i)if(!link2(a[i],g[i/2],g[2+i%2],h[i/2],h[2+i%2]))ok=false;
            if(!ok)continue;
            ++cnt;
            Sq b{g[0],h[0],g[1],h[1]},c{g[2],h[2],g[3],h[3]};
            auto q=bill(a,b,c),r=bill(b,a,turn(c)),s=bill(c,turn(a),turn(b));
            int value=q.value()+r.value()+s.value();
            int cap=q.price()+r.price()+s.price();
            if(cap<=17500 || (q.F+r.F+s.F)<=cutoff){
                cap+=gain(q,r.lost,s.lost)+gain(r,q.lost,s.other)+gain(s,q.other,r.other);
            }
            ++better[cap];
            if((q.F+r.F+s.F)<=cutoff && save.is_open()){
                save<<cap;
                for(auto face:{a,b,c})for(int v:face)save<<" "<<v;
                save<<"\n";
            }
            int fs=q.F+r.F+s.F;
            int ds=q.forward+r.forward+s.forward+q.back+r.back+s.back;
            leastCap=min(leastCap,min(q.F,50)+min(r.F,50)+min(s.F,50));
            leastF=min(leastF,fs);leastD=min(leastD,ds);
            ++hist[value];
            if(value<best){best=value;nmin=0;}
            if(value==best)++nmin;
        }
    }
    cout<<"{\"matrices\":"<<possible.size()<<",\"rows\":"<<nrow<<",\"pairs\":"<<npair
        <<",\"count\":"<<cnt<<",\"minimum\":"<<best<<",\"minimizers\":"<<nmin
        <<",\"leastCap\":"<<leastCap<<",\"leastF\":"<<leastF<<",\"leastD\":"<<leastD
        <<",\"next\":"<<next(hist.begin())->first<<",\"lower\":"<<125000+(best+5)/6<<"}\n";
    check(best==19320&&cnt==2128552);
    cout<<"{\"single_fork\":"<<special.begin()->first<<",\"single_count\":"<<special.begin()->second
        <<",\"full_minimum\":"<<better.begin()->first<<",\"full_count\":"<<better.begin()->second
        <<",\"next\":"<<next(better.begin())->first<<",\"lower\":"<<125000+(better.begin()->first+2)/3<<"}\n";
    check(better.begin()->first<=13500);
}
