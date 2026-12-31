// Classify all four-dimensional hits of weight 38. Input: one orbit
// representative per three-dimensional hit of size 15 to 18, inclusive.
// No popcount on a signed integer. All bit numbers lie in [0,63].
#include <cstdint>
#include <iostream>
#include <array>
#include <vector>
#include <map>
#include <algorithm>
#include <stdexcept>
#include <sstream>
#include <string>
using W=std::uint64_t;
using List=std::vector<W>;
static inline int pop(W v){return __builtin_popcountll(v);}
static inline W one(W v){return v&-v;}
static void check(bool b){if(!b)throw std::runtime_error("failed four-slice check");}
const List box=[](){
    List s={1};
    for(int shift:{1,4,16}){
        List r;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(W m:s)
            r.push_back((m<<(i*shift))|(m<<(j*shift)));
        s.swap(r);
    }
    check(s.size()==216);return s;
}();
bool hit(W t){for(W b:box)if(!(b&t))return false;return true;}
int budget=36;
struct Survey{
    W t,over;int ab,third;
    W a,b,c;
    List must,other,edges;
    std::map<std::array<W,2>,List> found;
    W calls=0,done=0,triples=0,tries=0,wins=0,minimal=0;
    void record(W d){
        check(pop(a)+pop(b)==ab && pop(c)==third && pop(d)+third+ab==budget);
        check(pop(a)<=pop(b)&&pop(b)<=third&&pop(c)<=pop(d));
        check(hit(a|b)&&hit(a|c)&&hit(b|c)&&hit(a|d)&&hit(b|d)&&hit(c|d));
        ++wins;
        // Retain only inclusion-minimal solutions. A point is necessary
        // exactly when some box of the full four-dimensional grid sees
        // it alone in the chosen set.
        for(auto x : {a,b,c,d}){
            W used=0;
            for(W r:box){
                W w=r&x;
                if(w && !(w&(w-1)) && !((r&a)&&(r&b)&&(r&c)&&(r&d)))used|=w;
            }
            if(used!=x)return;
        }
        ++minimal;
        std::cout<<"W "<<std::hex<<a<<' '<<b<<' '<<c<<' '<<d<<std::dec<<'\n';
    }
    template<bool fourth>
    void add(W used,W open,int k){
        if(fourth)++tries;else ++calls;
        W choose=0,dis=0;
        int low=65,lb=0;
        const auto& remain=fourth?other:must;
        for(W m:remain)if(!(m&used)){
            W v=m&open;
            if(!v||!k)return;
            if(!(dis&v)){
                dis|=v;
                if(++lb>k)return;
            }
            int len=pop(v);
            if(len<low){low=len;choose=v;}
        }
        if(!choose){
            if(!k){
                if(fourth)record(used);
                else{
                    ++done;c=used;
                    edges.clear();
                    for(W u:box)if(!(u&(over|c)))edges.push_back(t&u);
                    colour(over|one(t&~over),over);
                }
                return;
            }
            choose=open;
        }
        while(choose){
            W w=one(choose);choose^=w;open^=w;
            if(pop(open)<k-1)break;
            add<fourth>(used|w,open,k-1);
        }
    }
    void colour(W x,W y){
        int l=pop(x),r=pop(y);
        if(l>third||r>third)return;
        W free=t&~(x|y);
        W branch=0;int size=65;
        for(W e:edges){
            if((e&x)&&(e&y))continue;
            W v=e&free;
            if(!v)return;
            if(!(v&(v-1))){
                if(e&x)colour(x,y|v);
                else if(e&y)colour(x|v,y);
                return;
            }
            if(pop(v)<size){branch=v;size=pop(v);}
        }
        if(free){
            W w=one(branch?branch:free);
            colour(x|w,y);colour(x,y|w);return;
        }
        a=x;b=y;
        if(l>r||(l==r&&x>y))std::swap(a,b);
        check((a|b)==t&&(a&b)==over&&hit(a|c)&&hit(b|c));
        ++triples;
        if(ab+2*third==budget){
            auto& prev=found[{{a,b}}];
            for(W d:prev)if(hit(c|d))record(d);
            prev.push_back(c);
        }else{
            other.clear();
            for(W m:box)if(!(m&a)||!(m&b)||!(m&c))other.push_back(m);
            add<true>(0,~W(0),budget-ab-third);
        }
    }
    void solve(W root,W same,int size,int k){
        ab=size;third=k;t=root;over=same;
        check(hit(t)&& (t&over)==over && pop(t)+pop(over)==ab);
        for(W u:box)if(!(u&over)&&pop(t&u)==1)must.push_back(u);
        add<false>(0,~W(0),third);
        std::cout<<"S "<<ab<<' '<<third<<' '<<std::hex<<t<<' '<<over<<std::dec
                 <<' '<<calls<<' '<<done<<' '<<triples<<' '<<tries<<' '<<wins<<' '<<minimal<<'\n';
    }
};
void cases(W t,W avail,int q,W both,int ab,int k){
    if(!q){Survey z;z.solve(t,both,ab,k);return;}
    while(pop(avail)>=q){
        W w=one(avail);avail^=w;
        cases(t,avail,q-1,both|w,ab,k);
    }
}
int main(int argc,char**argv){
    int lo=argc>1?std::stoi(argv[1]):15;
    int hi=argc>2?std::stoi(argv[2]):18;
    if(argc>3)budget=std::stoi(argv[3]);
    check(budget==38);
    W t;int orbit;
    while(std::cin>>std::hex>>t>>std::dec>>orbit){
        int s=pop(t);
        check(15<=s&&s<=18&&orbit>0&&hit(t));
        for(int r=std::max(s,lo);r<=hi;r++){
            // For a+b<=16 and c<=9 the smaller enumeration already gives zero.
            for(int k=r<=16?10:9;2*k<=budget-r;++k)
                cases(t,t,r-s,0,r,k);
        }
        std::cout.flush();
    }
    check(std::cin.eof());
}
