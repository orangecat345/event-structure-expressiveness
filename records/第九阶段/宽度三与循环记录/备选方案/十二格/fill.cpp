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

int main(){
    start();
    W a,b,c;
    while(std::cin>>std::hex>>a>>b>>c){
        Search q;
        q.must({a,b,c});
        W visits=0,num=0;
        q.find(0,~W(0),10,[&](W w){
            ++num;
            std::cout<<std::hex<<w<<" ";
            return false;
        },visits);
        std::cout<<"R "<<std::dec<<num<<" "<<visits<<std::endl;
    }
    need(std::cin.eof());
}
