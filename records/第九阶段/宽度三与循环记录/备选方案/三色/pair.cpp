// Necessary compatibility at the intersections of two tight projections.
#include "cross.hpp"
using namespace X;
static bool accepts(const Direction& d,W a){
    for(auto& f:d.leave)if(std::binary_search(f.rows.begin(),f.rows.end(),a&f.mask))return true;
    return false;
}
struct Audit{
    std::array<W,8> h={};
    Vec solve(const Index& t,const Set& m){
        std::vector<Direction> v;
        for(int i=0;i<4;i++){
            v.emplace_back(t,Axis(m,i));
            const auto& x=v.back();
            h[0]+=x.choices;h[1]+=x.combinations;h[2]+=x.total;
        }
        std::stable_sort(v.begin(),v.end(),[](const Direction& a,const Direction& b){return a.total<b.total;});
        Vec ans;
        for(auto& a:v[0].leave)for(auto& b:v[1].leave){
            W p=a.mask&b.mask,free=all^(a.mask|b.mask);
            auto order=[p](W x,W y){return (x&p)<(y&p);};
            std::sort(a.rows.begin(),a.rows.end(),order);std::sort(b.rows.begin(),b.rows.end(),order);
            size_t z=0;
            for(W x:a.rows){
                while(z<b.rows.size()&&(b.rows[z]&p)<(x&p))z++;
                for(size_t j=z;j<b.rows.size()&&(b.rows[j]&p)==(x&p);j++){
                    ++h[3];
                    W s=x|b.rows[j];
                    for(W q=free;;q=(q-1)&free){
                        W u=s|q;
                        if(wt(u)>=18&&wt(u)<=20){
                            ++h[4];
                            if(accepts(v[2],u)){
                                ++h[5];
                                if(accepts(v[3],u)){++h[6];ans.push_back(u);}
                            }
                        }
                        if(!q)break;
                    }
                }
            }
        }
        unique(ans);h[7]=ans.size();
        for(W x:ans)require(std::binary_search(ans.begin(),ans.end(),all^x));
        return ans;
    }
};
int main(){
    Index t;
    std::vector<Set> v;
    std::string q;W h;
    while(std::cin>>q>>h){
        Set m=parse(q);require(size(m)==38);
        t.append(m);v.push_back(m);
    }
    require(std::cin.eof()&&!v.empty());
    t.finish();
    std::cout<<"I "<<v.size()<<" "<<t.data.size()<<" "<<t.added<<" "<<t.entries<<std::endl;
    for(size_t i=0;i<v.size();i++){
        Audit z;Vec result=z.solve(t,v[i]);
        std::cout<<"S "<<i;
        for(auto a:z.h)std::cout<<" "<<a;
        std::cout<<std::hex;
        for(auto b:result)std::cout<<" "<<b;
        std::cout<<std::dec<<"\n";
    }
}
