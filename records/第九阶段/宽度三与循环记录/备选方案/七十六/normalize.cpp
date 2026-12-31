// Independent verification of 38-point witnesses. Check all 1296 orders
// directly, then sort slices by cardinality and private-order multiplicities.
// Exhaust all ties, selecting the smallest word in little-index bit order.
#include "grid.hpp"
using namespace G;
using Key=std::pair<int,std::vector<int>>;
using Keys=std::array<Key,4>;
template<class T> std::vector<P> ascending(const T& v){
    std::vector<P> result;
    for(const P& p:perms){
        bool ok=true;
        for(int i=1;i<4;i++)if(v[p[i]]<v[p[i-1]]){ok=false;break;}
        if(ok)result.push_back(p);
    }
    require(!result.empty());
    return result;
}
bool lex(const Set& a,const Set& b){
    for(int j=3;j>=0;j--)if(a[j]!=b[j])return a[j]<b[j];
    return false;
}
struct Lab{
    Set best={};int ties=0;
    std::array<P,38> points;
    std::array<std::vector<P>,4> opts;
    std::array<Keys,4> shape;
    Lab(const Set& m){
        require(size(m)==38);
        int counts[256]={};
        for(auto& q:orders){
            Set h=both(m,q);int n=size(h);require(n);
            if(n==1)for(int j=0;j<4;j++)if(h[j])++counts[64*j+__builtin_ctzll(h[j])];
        }
        int k=0;
        for(int i=0;i<256;i++)if(in(m,i)){
            require(counts[i]>0);
            for(int j=0;j<4;j++){
                int s=i>>(2*j)&3;
                auto& row=shape[j][s];
                ++row.first;row.second.push_back(counts[i]);points[k][j]=s;
            }
            ++k;
        }
        require(k==38);
        for(int j=0;j<4;j++){
            for(auto& row:shape[j])std::sort(row.second.begin(),row.second.end());
            for(auto& p:ascending(shape[j])){
                P inv;
                for(int i=0;i<4;i++)inv[p[i]]=i;
                opts[j].push_back(inv);
            }
            std::sort(shape[j].begin(),shape[j].end());
        }
        for(auto& d:ascending(shape))
            for(auto& b:opts[d[0]])for(auto& c:opts[d[1]])
                for(auto& e:opts[d[2]])for(auto& f:opts[d[3]]){
                    Set a={};
                    for(auto& r:points)put(a,b[r[d[0]]]+4*c[r[d[1]]]+16*e[r[d[2]]]+64*f[r[d[3]]]);
                    if(!ties||lex(a,best)){best=a;ties=1;}
                    else if(a==best)++ties;
                }
        require(ties&&7962624%ties==0&&size(best)==38);
    }
};
int main(){
    std::string t;
    W count=0;
    std::map<Set,int> classes;
    while(std::cin>>t){
        require(t=="W");
        Set m;
        for(auto& v:m)std::cin>>std::hex>>v;
        require(!std::cin.fail());
        Lab q(m);
        int g=7962624/q.ties;
        auto entry=classes.emplace(q.best,g);
        require(entry.first->second==g);
        ++count;
    }
    require(std::cin.eof());
    for(auto& p:classes){emit(p.first);std::cout<<" "<<std::dec<<p.second<<'\n';}
    std::cout<<"R "<<count<<" "<<classes.size()<<'\n';
}
