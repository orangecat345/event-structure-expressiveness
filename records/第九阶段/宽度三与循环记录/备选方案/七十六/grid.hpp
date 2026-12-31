#ifndef GRID38_HPP
#define GRID38_HPP
#include <algorithm>
#include <array>
#include <vector>
#include <cstdint>
#include <iostream>
#include <string>
#include <stdexcept>
#include <fstream>
#include <map>
#include <iomanip>
namespace G {
using W=std::uint64_t;
using Set=std::array<W,4>;
using Grid=std::vector<Set>;
using P=std::array<int,4>;
using Profile=std::array<P,4>;
static inline void require(bool test){if(!test)throw std::runtime_error("grid input/case error");}
static inline int wt(W m){return __builtin_popcountll(m);}
static inline int common(const Set& a,const Set& b){
    return wt(a[0]&b[0])+wt(a[1]&b[1])+wt(a[2]&b[2])+wt(a[3]&b[3]);
}
static inline int size(const Set& a){return common(a,a);}
static inline bool meet(const Set& a,const Set& b){
    return ((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3]))!=0;
}
static inline void put(Set& a,int i){a[i/64]|=W(1)<<(i%64);}
static inline bool in(const Set& a,int i){return (a[i/64]>>(i%64))&1;}
static inline Set diff(const Set& a,const Set& b){return {a[0]^b[0],a[1]^b[1],a[2]^b[2],a[3]^b[3]};}
static inline Set both(const Set& a,const Set& b){return {a[0]&b[0],a[1]&b[1],a[2]&b[2],a[3]&b[3]};}
inline Set parse(std::string s){
    require(s.size()==64);
    Set v;
    for(int i=0;i<4;i++)v[i]=std::stoull(s.substr(48-16*i,16),nullptr,16);
    return v;
}
inline void emit(const Set& q){
    std::cout<<std::hex<<std::setfill('0');
    for(int i=3;i>=0;i--)std::cout<<std::setw(16)<<q[i];
    std::cout<<std::dec;
}
inline Profile margins(const Set& a){
    Profile p={};
    for(int i=0;i<256;i++)if(in(a,i))
        for(int j=0;j<4;j++)++p[j][(i>>(2*j))&3];
    return p;
}
inline int score(const Set& a){
    static const int weight[]={132,-6,8,6,12};
    int s=0;
    for(int i=0;i<256;i++)if(in(a,i))for(int j=0;j<i;j++)if(in(a,j)){
        int d=i^j;s+=weight[wt((d|(d>>1))&85)];
    }
    return s;
}
const Grid orders=[](){
    Grid res;
    constexpr int pairs[]={3,5,6,9,10,12};
    for(int a:pairs)for(int b:pairs)for(int c:pairs)for(int d:pairs){
        Set q={};
        for(int i=0;i<256;i++)if((a>>(i&3)&1)&&(b>>((i>>2)&3)&1)&&(c>>((i>>4)&3)&1)&&(d>>(i>>6)&1))put(q,i);
        require(size(q)==16);res.push_back(q);
    }
    require(res.size()==1296);
    return res;
}();
const std::vector<P> perms=[](){
    P p={0,1,2,3};
    std::vector<P> r;
    do{r.push_back(p);}while(std::next_permutation(p.begin(),p.end()));
    require(r.size()==24);return r;
}();
inline Grid orbit(const Set& t,int expected){
    Grid out;
    out.reserve(7962624);
    for(auto& d:perms){
        Set a={};
        for(int i=0;i<256;i++)if(in(t,i)){
            int v=0;
            for(int j=0;j<4;j++)v|=((i>>(2*j))&3)<<(2*d[j]);
            put(a,v);
        }
        for(auto& p:perms)for(auto& q:perms){
            Set b={};
            for(int i=0;i<16;i++){
                int v=p[i%4]+4*q[i/4];
                for(int j=0;j<4;j++)
                    b[j]|=((a[j]>>i)&W(0x0001000100010001))<<v;
            }
            for(auto& r:perms){
                Set c={};
                for(int j=0;j<4;j++)for(int k=0;k<4;k++)
                    c[j]|=((b[j]>>(16*k))&W(65535))<<(16*r[k]);
                for(auto& s:perms)out.push_back(Set{c[s[0]],c[s[1]],c[s[2]],c[s[3]]});
            }
        }
    }
    std::sort(out.begin(),out.end());
    out.erase(std::unique(out.begin(),out.end()),out.end());
    require(int(out.size())==expected&&std::binary_search(out.begin(),out.end(),t));
    return out;
}
} // G
#endif
