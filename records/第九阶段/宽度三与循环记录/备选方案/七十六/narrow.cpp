// Case 18,18,20,20. Fix a 38-point mixed pair U. One of the
// twelve small minimal covers T lies in the two lighter drawers.
// Necessarily one of the following holds:
// |T|=35, |T intersect U|=17, T xor U hits every order,
// |T|=35, |T intersect U|=18, T xor U lacks at most one position,
// |T|=36, |T intersect U|=18, T xor U hits every order.
#include "grid.hpp"
using namespace G;
struct Record{
    W counts[2]={};
    W possible=0;
    void check(const Set& x,const Set& y,int i,int a,int b,int spare){
        ++counts[i-17];
        Set q=diff(x,y),options={~W(0),~W(0),~W(0),~W(0)};
        for(auto& v:orders)if(!meet(q,v)){
            if(!spare)return;
            options=both(options,v);
            if(!size(options))return;
        }
        ++possible;
        std::cout<<"P "<<a<<" "<<b<<" "<<i<<" ";
        emit(x);std::cout<<" ";emit(y);std::cout<<'\n';
    }
};
template<int m>
void compare(const Grid& x,const Grid& y,int id){
    Record r;
    // A block of transformed cores fits in L1 cache. Use word-level
    // population counts. The data order never changes a test.
    for(size_t p=0;p<x.size();p+=512){
        auto last=std::min(p+512,x.size());
        for(size_t j=0;j<y.size();j++){
            const Set& b=y[j];
            for(size_t k=p;k<last;k++){
                int z=common(x[k],b);
                if(z>=m-18&&z<=18)r.check(x[k],b,z,id,int(j),z-(m-18));
            }
        }
    }
    std::cout<<"S "<<id<<' '<<m<<' '<<x.size()<<' '<<y.size()<<' '
             <<r.counts[0]<<' '<<r.counts[1]<<' '<<r.possible<<'\n';
    std::cout.flush();
}
int main(int argc,char** argv){
    require(argc>=4);
    int low=std::stoi(argv[2]),high=std::stoi(argv[3]);
    Grid y;std::string s;int val;
    while(std::cin>>s>>val){
        auto t=parse(s);require(size(t)==38&&val==score(t));
        y.push_back(t);
    }
    require(std::cin.eof()&&!y.empty());
    std::ifstream src(argv[1]);require(src.good());
    int id=0;
    while(src>>s>>val){
        if(low<=id&&id<high){
            auto t=parse(s);
            auto v=orbit(t,val);
            if(size(t)==35)compare<35>(v,y,id);
            else {require(size(t)==36);compare<36>(v,y,id);}
        }
        ++id;
    }
    require(src.eof()&&0<=low&&low<high&&high<=id);
}
