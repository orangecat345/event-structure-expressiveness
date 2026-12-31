// The bottom three rows of a 4 x 4 projection with 12 occupied cells.
//   E F G - / H I J - / K - - L
// Require every intersection of two of those rows with any two columns
// to contain a three dimensional hitting set.
#include <array>
#include <map>
#include <string>
#include <algorithm>
#include <vector>
#include <iostream>
#include <cstdint>
#include <stdexcept>
#include <set>
using W=std::uint64_t;
using Row=std::array<W,4>;
using Sizes=std::array<int,8>;
using Track=std::array<W,10>;
using List=std::vector<W>;
int wt(W x){return __builtin_popcountll(x);}
W one(W x){return x&-x;}
void need(bool b){if(!b)throw std::invalid_argument("bad three-row table");}
List boxes;
void start(){
    boxes={1};
    for(int step:{1,4,16}){
        List z;
        for(auto b:boxes)for(int x=0;x<4;x++)for(int y=0;y<x;y++)
            z.push_back((b<<(step*x))|(b<<(step*y)));
        boxes.swap(z);
    }
    need(boxes.size()==216);
}
bool hit(W a){for(auto b:boxes)if(!(b&a))return false;return true;}
struct Pool{
    std::map<std::array<int,4>,std::set<Row>> cases;
    void add(Row u,int extra){
        for(int i=0;i<4;i++){
            for(int j=i+1;j<4;j++)need(hit(u[i]|u[j]));
        }
        cases[{wt(u[0])+extra,wt(u[1]),wt(u[2]),wt(u[3])}].insert(u);
    }
    void build(const Row& s){
        int n=0;for(auto v:s)n+=wt(v);
        need(n==35||n==36);
        for(int idx=0;idx<4;idx++){
            Row t={};
            for(int i=0;i<256;i++)if(s[i/64]>>(i%64)&1){
                int r=i>>(2*idx)&3;
                int m=((1<<(2*idx))-1);
                int c=(i&m)|((i>>2)&~m);
                t[r]|=W(1)<<c;
            }
            std::sort(t.begin(),t.end());
            do{
                add(t,0);
                if(n==35){
                    add(t,1);
                    for(int i=0;i<4;i++)for(W z=~t[i];z;z^=one(z)){
                        auto u=t;
                        u[i]|=one(z);add(u,0);
                    }
                }
            }while(std::next_permutation(t.begin(),t.end()));
        }
    }
};
struct Search{
    W todo[216];int n=0;
    void must(std::initializer_list<W> masks){
        n=0;
        for(auto v:boxes)for(auto m:masks)if(!(m&v)){todo[n++]=v;break;}
    }
    template<class F>bool find(W s,W rest,int k,const F& yes,W& calls){
        ++calls;
        int cost=0,low=65;
        W taken=0,branch=0;
        for(int i=0;i<n;i++)if(!(s&todo[i])){
            W u=todo[i]&rest;
            if(!u||!k)return false;
            if(!(u&taken)){
                if(++cost>k)return false;
                taken|=u;
            }
            if(wt(u)<low){low=wt(u);branch=u;}
        }
        if(!branch){
            if(!k)return yes(s);
            branch=rest;
        }
        while(branch&&wt(rest)>=k){
            W p=one(branch);rest^=p;branch^=p;
            if(find(s|p,rest,k-1,yes,calls))return true;
        }
        return false;
    }
};
using Eight=std::array<W,8>;
struct Three{
    List masks[2];
    std::map<W,List> parts[2];
    void load(){
        std::vector<std::array<int,4>> names;
        std::array<int,4> p={0,1,2,3};
        do{names.push_back(p);}while(std::next_permutation(p.begin(),p.end()));
        int total;std::cin>>total;need(total==15);
        for(int g=0;g<total;g++){
            int n;W q;std::cin>>std::hex>>q>>std::dec>>n;
            List out;
            std::array<int,3> order={0,1,2};
            do{
                std::vector<std::array<int,3>> coordinates;
                for(W t=q;t;t^=one(t)){
                    int x=__builtin_ctzll(t);
                    coordinates.push_back({x>>(2*order[0])&3,x>>(2*order[1])&3,x>>(2*order[2])&3});
                }
                for(auto& a:names)for(auto& b:names)for(auto& c:names){
                    W w=0;
                    for(auto& z:coordinates)w|=W(1)<<(a[z[0]]+4*b[z[1]]+16*c[z[2]]);
                    out.push_back(w);
                }
            }while(std::next_permutation(order.begin(),order.end()));
            std::sort(out.begin(),out.end());out.erase(std::unique(out.begin(),out.end()),out.end());
            need(int(out.size())==n&&hit(q)&&wt(q)==15+(g>0));
            auto& t=masks[g>0];t.insert(t.end(),out.begin(),out.end());
        }
        for(auto& v:masks){
            std::sort(v.begin(),v.end());
            need(std::unique(v.begin(),v.end())==v.end());
        }
        need(masks[0].size()==6912&&masks[1].size()==432000);
    }
    const List& get(W e,int h){
        int t=wt(e)+h-15;need(t==0||t==1);
        auto& p=parts[t];auto it=p.find(e);
        if(it!=p.end())return it->second;
        auto& a=p[e];
        for(auto w:masks[t])if((w&e)==e)a.push_back(w^e);
        if(t==1)for(auto w:get(e,h-1))
            for(W k=e;k;k^=one(k))a.push_back(w|one(k));
        return a;
    }
};
Three cat;
struct Test{
    Sizes v;Track z={};Eight answer={};
    int e,h,k,i,j;W x,f,g,l;
    // First choose I and J compatible with F,G,L. E and H must
    // cover together, and H union K must cover with I, J and L.
    template<class Func>bool sides(const Func& visit){
        int overlap=e+k-wt(x);
        need(overlap==0||overlap==1);
        for(W q=x;;q=(q-1)&x){
            if(wt(q)==k){
                for(W r=overlap?q:0;;r^=one(r)){
                    if(!overlap||r){
                        W m=(x^q)|one(r);
                        need(wt(m)==e);
                        if(visit(m,q))return true;
                    }
                    if(!r)break;
                }
            }
            if(!q)break;
        }
        return false;
    }
    bool accept(W m,W hset,W q,W y,W w){
        answer={m,hset,q,f,g,y,w,l};++z[8];
        need(hit(m|hset)&&hit(f|y)&&hit(g|w)&&hit(l|y)&&hit(l|w)&&hit(y|w));
        need(hit(hset|q|y)&&hit(hset|q|w)&&hit(hset|q|l)&&hit(f|g));
        need(hit(m|q|f)&&hit(m|q|g)&&hit(m|q|l)&&hit(f|l)&&hit(g|l));
        return true;
    }
    bool evaluate(const Row& row){
        e=v[0];h=v[1];k=v[2];i=v[5];j=v[6];
        x=row[0];f=row[1];g=row[2];l=row[3];
        need(wt(f)==v[3]&&wt(g)==v[4]&&wt(l)==v[7]);
        Search A,B,C;
        ++z[1];
        std::vector<std::array<W,3>> candidates;
        bool init=false;
        auto right=[&](W y){
            ++z[3];
            if(e+h<=16){
                if(!init){
                    init=true;
                    sides([&](W m,W q){
                        ++z[6];
                        for(auto ha:cat.get(m,h)){
                            ++z[7];
                            if(hit(ha|q|l))candidates.push_back({m,ha,q});
                        }
                        return false;
                    });
                }
                for(auto& p:candidates){
                    W t=p[1]|p[2];
                    if(!hit(t|y))continue;
                    ++z[5];
                    auto done=[&](W w){return accept(p[0],p[1],p[2],y,w);};
                    if(j+wt(g)<=16){
                        for(auto w:cat.get(g,j)){
                            ++z[4];
                            if(hit(w|l)&&hit(w|y)&&hit(w|t))return done(w);
                        }
                    }else{
                        B.must({g,l,y,t});
                        if(B.find(0,~W(0),j,done,z[4]))return true;
                    }
                }
                return false;
            }
            auto test=[&](W w){
                ++z[5];
                return sides([&](W m,W q){
                    ++z[6];
                    C.must({m,q|l,q|y,q|w});
                    return C.find(0,~W(0),h,[&](W a){
                        return accept(m,a,q,y,w);
                    },z[7]);
                });
            };
            if(j+wt(g)<=16){
                for(auto w:cat.get(g,j)){
                    ++z[4];
                    if(hit(w|l)&&hit(w|y)&&test(w))return true;
                }
                return false;
            }
            B.must({g,l,y});
            return B.find(0,~W(0),j,test,z[4]);
        };
        if(i+wt(f)<=16){
            for(auto m:cat.get(f,i)){
                ++z[2];if(hit(m|l)&&right(m))return true;
            }
            return false;
        }
        A.must({f,l});
        return A.find(0,~W(0),i,right,z[2]);
    }
};
int main(){
    start();cat.load();Pool pool;
    int n,m;std::cin>>n>>m;
    for(int i=0;i<n;i++){
        std::string s;std::cin>>s;need(s.size()==64);
        Row q;
        for(int j=0;j<4;j++)q[j]=std::stoull(s.substr(48-16*j,16),nullptr,16);
        pool.build(q);
    }
    for(int i=0;i<m;i++){
        Test t;auto& v=t.v;
        for(int& r:v)std::cin>>r;
        need(bool(std::cin));
        auto& cases=pool.cases[{v[0]+v[2],v[3],v[4],v[7]}];
        t.z[0]=cases.size();
        for(auto& q:cases)if(t.evaluate(q))break;
        std::cout<<"S "<<i;
        for(int r:v)std::cout<<" "<<r;
        for(W j:t.z)std::cout<<" "<<j;
        if(t.z[8])for(auto r:t.answer)std::cout<<" "<<std::hex<<r<<std::dec;
        std::cout<<std::endl;
    }
}
