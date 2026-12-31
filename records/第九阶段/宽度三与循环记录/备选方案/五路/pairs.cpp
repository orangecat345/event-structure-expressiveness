// A and B hit together; so do A and C, B and C. For two critical
// subcovers of A+B and A+C, try to meet the boxes missed by their xor
// with just the spare positions from the intersection argument.
#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <iostream>
#include <string>
#include <vector>
#include <map>
using W=std::uint64_t;
using P=std::array<int,4>;
using Set=std::array<W,4>;
using Vec=std::vector<Set>;
void need(bool b){if(!b)throw std::runtime_error("failed core pair check");}
inline int wt(W x){return __builtin_popcountll(x);}
inline int sizeOf(const Set& x){return wt(x[0])+wt(x[1])+wt(x[2])+wt(x[3]);}
inline int common(const Set& x,const Set& y){
    return wt(x[0]&y[0])+wt(x[1]&y[1])+wt(x[2]&y[2])+wt(x[3]&y[3]);
}
inline bool meet(const Set& x,const Set& y){
    return (x[0]&y[0])|(x[1]&y[1])|(x[2]&y[2])|(x[3]&y[3]);
}
inline Set unite(const Set& x,const Set& y){
    return {{x[0]|y[0],x[1]|y[1],x[2]|y[2],x[3]|y[3]}};
}
inline Set diff(const Set& x,const Set& y){
    return {{x[0]^y[0],x[1]^y[1],x[2]^y[2],x[3]^y[3]}};
}
void put(Set& x,int i){x[i>>6]|=W(1)<<(i&63);}
bool at(const Set& x,int i){return (x[i>>6]>>(i&63))&1;}
std::vector<P> perms;
Vec boxes;
void init(){
    P p={{0,1,2,3}};
    do{perms.push_back(p);}while(std::next_permutation(p.begin(),p.end()));
    for(int b=0;b<1296;b++){
        Set s={};
        for(int i=0;i<256;i++){
            constexpr int pairs[]={3,5,6,9,10,12};
            bool ok=true;
            for(int r=b,v=i,d=0;d<4;d++,r/=6,v/=4)
                if(!(pairs[r%6]&(1<<(v%4))))ok=false;
            if(ok)put(s,i);
        }
        need(sizeOf(s)==16);boxes.push_back(s);
    }
}
struct Work{
    W calls=0;
    bool fill(const Set& done,int left,int start){
        ++calls;
        Set occupied={};int lb=0;int j=-1;
        for(int i=start;i<int(boxes.size());i++)if(!meet(boxes[i],done)){
            if(!left)return false;
            if(j==-1)j=i;
            if(!meet(boxes[i],occupied)){
                occupied=unite(boxes[i],occupied);
                if(++lb>left)return false;
            }
        }
        if(j==-1)return true;
        for(int i=0;i<256;i++)if(at(boxes[j],i)){
            Set now=done;
            put(now,i);
            if(fill(now,left-1,j+1))return true;
        }
        return false;
    }
    W tried=0,possible=0;
    std::array<W,37> hist={};
    void check(const Set& x,const Set& y,int low,int high){
        int k=common(x,y);
        if(k<low||k>high)return;
        ++hist[k];++tried;
        if(fill(diff(x,y),k-low,0))++possible;
    }
};
struct Core{
    Set m;int n,orbit;
    Core(std::string u,int r):orbit(r){
        need(u.size()==64);
        for(int i=0;i<4;i++)m[i]=std::stoull(u.substr(48-16*i,16),nullptr,16);
        n=sizeOf(m);need(n>=35&&n<=37);
        Set used={};
        for(auto& b:boxes){
            int v=common(m,b);
            need(v);
            if(v==1)used=unite(used,b);
        }
        need(common(used,m)==n);
    }
    template<class Func>void all(const Func& visit)const{
        W count=0,fixed=0;
        P cell[37];
        for(auto& d:perms){
            int t=0;
            for(int j=0;j<256;j++)if(at(m,j)){
                cell[t++]={{(j>>(2*d[0]))&3,(j>>(2*d[1]))&3,(j>>(2*d[2]))&3,(j>>(2*d[3]))&3}};
            }
            need(t==n);
            for(auto& a:perms)for(auto& b:perms)for(auto& c:perms)for(auto& e:perms){
                Set v={};
                for(int j=0;j<t;j++){
                    const auto& w=cell[j];
                    put(v,a[w[0]]+4*b[w[1]]+16*c[w[2]]+64*e[w[3]]);
                }
                if(v==m)++fixed;
                ++count;visit(v);
            }
        }
        need(count==7962624&&fixed*orbit==count);
    }
};
int main(int argc,char**argv){
    init();
    int s=argc>1?std::stoi(argv[1]):54;
    need(s>=53&&s<=57);
    std::vector<Core> a;std::string w;int r;
    while(std::cin>>w>>r)a.emplace_back(w,r);
    need(std::cin.eof()&&!a.empty());
    int lo=argc>2?std::stoi(argv[2]):0;
    int hi=argc>3?std::stoi(argv[3]):int(a.size());
    need(0<=lo&&lo<hi&&hi<=int(a.size()));
    for(int j=lo;j<hi;j++){
        auto& y=a[j];
        std::vector<Work> job(j+1);
        y.all([&](const Set& v){
            for(int i=0;i<=j;i++)job[i].check(a[i].m,v,a[i].n+y.n-s,s-35);
        });
        for(int i=0;i<=j;i++){
            const auto& t=job[i];W mul=7962624/y.orbit;
            need(t.tried%mul==0&&t.calls%mul==0&&t.possible%mul==0);
            std::cout<<s<<' '<<i<<' '<<j<<' '<<t.tried/mul<<' '<<t.calls/mul<<' '<<t.possible/mul;
            for(int k=a[i].n+y.n-s;k<=s-35;k++){
                need(t.hist[k]%mul==0);
                std::cout<<' '<<t.hist[k]/mul;
            }
            std::cout<<'\n';
        }
        std::cout.flush();
    }
}
