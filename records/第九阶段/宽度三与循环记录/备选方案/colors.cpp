// Finite four-lane catalogue proof. Input T from layers.py, one representative
// per symmetry class. Only unsigned 64-bit masks represent subsets of [4]^3.
// C++14: g++ -std=c++14 -O3 colors.cpp -o colors
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <stdexcept>
#include <map>
#include <string>
using U=std::uint64_t;
using Vec=std::vector<U>;
int count(U m){
#if defined(__GNUC__)
    return __builtin_popcountll(m);
#else
    int k=0;for(;m;m&=m-1)++k;return k;
#endif
}
U first(U m){return m&(~m+1);}
void require(bool p){if(!p)throw std::runtime_error("finite check failed");}
Vec allboxes(){
    Vec v;
    for(int a=1;a<16;++a)if(count(a)==2)
    for(int b=1;b<16;++b)if(count(b)==2)
    for(int c=1;c<16;++c)if(count(c)==2){
        U m=0;
        for(int i=0;i<64;++i)
            if((a&(1<<(i%4)))&&(b&(1<<(i/4%4)))&&(c&(1<<(i/16))))m|=U(1)<<i;
        v.push_back(m);
    }
    require(v.size()==216);return v;
}
const Vec box=allboxes();
bool covers(U m){for(U b:box)if(!(b&m))return false;return true;}
struct Audit {
    U t=0,p=0,c=0;            // T=A union B; P=A intersect B; C a third plane.
    int ab=0,third=0;
    Vec mandatory,edges;
    U nodes=0,leaves=0,splits=0,extensions=0;
    std::map<std::array<U,2>,Vec> hits;
    void split(U red,U blue){
        // Every remaining edge needs at least one point of each colour.
        U left=t&~(red|blue);
        int r=count(red),s=count(blue);
        int max_size=(ab==15?10:9);
        if(r>max_size||s>max_size)return;
        if(ab==17&&(r<8-count(left)||s<8-count(left)))return;
        U best=0;int min_length=65;
        for(U e:edges){
            if((e&red)&&(e&blue))continue;
            U v=left&e;
            if(!v)return;
            if(count(v)==1){
                if(e&red)split(red,blue|v);
                else if(e&blue)split(red|v,blue);
                return;          // With neither colour, a singleton cannot suffice.
            }
            if(count(v)<min_length){min_length=count(v);best=v;}
        }
        if(left){
            U x=first(best?best:left);
            split(red|x,blue);split(red,blue|x);return;
        }
        require((red&blue)==p&&(red|blue)==t&&covers(red|c)&&covers(blue|c));
        if(r>s||(r==s&&red>blue))std::swap(red,blue);
        ++splits;
        auto& prev=hits[{{red,blue}}];
        for(U d:prev)if(covers(c|d)){
            require(covers(red|d)&&covers(blue|d));
            ++extensions;
            std::cout<<"W "<<std::hex<<red<<' '<<blue<<' '<<std::min(c,d)<<' '<<std::max(c,d)<<std::dec<<'\n';
        }
        prev.push_back(c);
    }
    void test(U m){
        require(count(m)==third);
        ++leaves;c=m;
        edges.clear();
        for(U b:box)if(!(b&(c|p)))edges.push_back(b&t);
        // Ignore global colour exchange. P already carries both colours.
        split(p|first(t&~p),p);
    }
    void enumerate(U used,U available,int k){
        // Every box containing only one point of T outside P needs C there
        // unless P also meets it. Such a box itself is the hitting constraint.
        ++nodes;
        U disjoint=0,choice=0;int bound=0,size=65;
        for(U b:mandatory)if(!(b&used)){
            U v=b&available;
            if(!v)return;
            if(!(v&disjoint)){
                disjoint|=v;
                if(++bound>k)return;
            }
            if(count(v)<size){size=count(v);choice=v;}
        }
        if(!choice){
            if(k==0){test(used);return;}
            choice=available;
        }
        // Partition all completions by the first selected point of choice.
        while(choice){
            U x=first(choice);choice^=x;available^=x;
            if(count(available)<k-1)break;
            enumerate(used|x,available,k-1);
        }
    }
    void run(U root,U both,int total,int l){
        t=root;p=both;ab=total;third=l;
        require((p&t)==p&&ab==count(t)+count(p)&&covers(t));
        for(U b:box)if(!(b&p)&&count(b&t)==1)mandatory.push_back(b);
        enumerate(0,~U(0),third);
        std::cout<<"R "<<ab<<' '<<third<<' '<<std::hex<<t<<' '<<p<<std::dec
                 <<' '<<mandatory.size()<<' '<<nodes<<' '<<leaves<<' '<<splits<<' '<<extensions<<'\n';
    }
};
void overlap(U root,U rem,int k,U p,int total,int l){
    if(k==0){Audit z;z.run(root,p,total,l);return;}
    while(count(rem)>=k){
        U x=first(rem);rem^=x;
        overlap(root,rem,k-1,p|x,total,l);
    }
}
int main(int argc,char**argv){
    bool just_lower=argc==2&&std::string(argv[1])=="--lower";
    U root;int orbit,lines=0;
    while(std::cin>>std::hex>>root>>std::dec>>orbit){
        require(orbit>0&&count(root)>=15&&count(root)<=17);++lines;
        if(count(root)<=16)overlap(root,root,16-count(root),0,16,9);
        if(!just_lower){
            if(count(root)==15)overlap(root,root,0,0,15,10);
            overlap(root,root,17-count(root),0,17,9);
        }
        std::cout.flush();
    }
    require(std::cin.eof()&&lines>0);
}
