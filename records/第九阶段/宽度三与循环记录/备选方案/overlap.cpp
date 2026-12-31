// Second finite proof. No private-box lists or two-colour search.
// Enumerate labelled 3-dimensional catalogues directly, independently
// expand the proposed representatives, compare the two sorted arrays,
// then intersect pairs of catalogues to recover triples A,B,C.
#include <cstdint>
#include <iostream>
#include <array>
#include <vector>
#include <map>
#include <algorithm>
#include <stdexcept>
#include <sstream>
#include <string>
namespace {
using W=std::uint64_t;
using V=std::vector<W>;
using Perm=std::array<int,4>;
using Grid=std::array<V,18>;
inline W one(W u){return u&-u;}
inline int weight(W u){
#if defined(__GNUC__)
    return __builtin_popcountll(u);
#else
    int n=0;while(u)u&=u-1,++n;return n;
#endif
}
void check(bool test){if(!test)throw std::runtime_error("overlap verifier failed");}
std::vector<Perm> permutations;
V squares,cubes;
bool pass[65536];
std::vector<int> row[7];
void planes(){
    Perm p={{0,1,2,3}};
    do{permutations.push_back(p);}while(std::next_permutation(p.begin(),p.end()));
    V two;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)two.push_back((W(1)<<j)|(W(1)<<i));
    auto lift=[&](const V& lower,int shift,V& result){
        for(W u:lower)for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)
            result.push_back((u<<(shift*i))|(u<<(shift*j)));
    };
    lift(two,4,squares);lift(squares,16,cubes);
    check(squares.size()==36&&cubes.size()==216);
    for(int i=0;i<65536;i++){
        pass[i]=true;
        for(W q:squares)if(!(i&q))pass[i]=false;
        if(weight(i)<=6){check(!pass[i]);row[weight(i)].push_back(i);}
    }
}
bool full(W m){for(W q:cubes)if(!(q&m))return false;return true;}
void matrices(int a,int b,int c,int d,V& out){
    std::vector<int> middle,last,finals;
    for(int p:row[a]){
        middle.clear();last.clear();
        for(int s:row[c])if(pass[p|s])middle.push_back(s);
        for(int s:row[d])if(pass[p|s])last.push_back(s);
        for(int q:row[b]){
            if((a==b&&q<p)||!pass[p|q])continue;
            finals.clear();
            for(int s:last)if(pass[q|s])finals.push_back(s);
            for(int r:middle){
                if((b==c&&r<q)||!pass[q|r])continue;
                for(int s:finals)if(pass[r|s]&&(c!=d||s>r)){
                    int x[4]={p,q,r,s};
                    for(const auto& l:permutations){
                        W t=0;
                        for(int i=0;i<4;i++)t|=W(x[l[i]])<<(16*i);
                        out.push_back(t);
                    }
                }
            }
        }
    }
}
void generate(Grid& g){
    for(int n=15;n<=17;n++){
        for(int a=0;a<=n/4;a++)for(int b=a;3*b+a<=n;b++)if(a+b>=7)
        for(int c=b;2*c+a+b<=n;c++){
            int d=n-a-b-c;check(d<=6&&a>=2);matrices(a,b,c,d,g[n]);
        }
        auto& all=g[n];std::sort(all.begin(),all.end());
        check(std::adjacent_find(all.begin(),all.end())==all.end());
        std::cout<<"G "<<n<<' '<<all.size()<<std::endl;
    }
}
struct Root{W t;int size;};
void orbits(const std::vector<Root>& reps,const Grid& g){
    for(int n=15;n<=17;n++){
        V group,one_rep;int q=0;
        for(auto r:reps)if(weight(r.t)==n){
            check(full(r.t));++q;one_rep.clear();
            int ax[3]={1,4,16};
            do{
                std::array<std::array<int,3>,17> cells;int cnt=0;
                for(int i=0;i<64;i++)if((r.t>>i)&1)
                    cells[cnt++]={{i/ax[0]%4,i/ax[1]%4,i/ax[2]%4}};
                for(auto& a:permutations)for(auto& b:permutations)for(auto& c:permutations){
                    W t=0;
                    for(int k=0;k<cnt;k++){
                        auto& v=cells[k];
                        t|=W(1)<<(16*a[v[0]]+4*b[v[1]]+c[v[2]]);
                    }
                    one_rep.push_back(t);
                }
            }while(std::next_permutation(ax,ax+3));
            std::sort(one_rep.begin(),one_rep.end());
            auto end=std::unique(one_rep.begin(),one_rep.end());
            check(end-one_rep.begin()==r.size);
            group.insert(group.end(),one_rep.begin(),end);
        }
        std::sort(group.begin(),group.end());
        check(group==g[n]);
        std::cout<<"O "<<n<<' '<<q<<' '<<group.size()<<std::endl;
    }
}
template<class Op>
void subsets(W mask,int k,const Op& visit,W start=0){
    if(k==0){visit(start);return;}
    if(k==weight(mask)){visit(start|mask);return;}
    while(weight(mask)>=k){
        W x=one(mask);mask^=x;subsets(mask,k-1,visit,start|x);
    }
}
struct Sweep {
    std::map<std::array<W,2>,V> prior;
    W pairs=0,tried=0,hits=0,solutions=0;
    void result(W x,W y,W z){
        check(full(x|y)&&full(x|z)&&full(y|z));
        hits++;
        auto& list=prior[{{x,y}}];
        for(W other:list)if(full(other|z)){
            ++solutions;
            std::cout<<"W "<<std::hex<<x<<' '<<y<<' '<<std::min(z,other)<<' '<<std::max(z,other)<<std::dec<<'\n';
        }
        list.push_back(z);
    }
    void triples(W t,const Grid& g,int a,int b,int c){
        int p=a+b-weight(t);if(p<0)return;
        for(int n=15;n<=a+c;n++){
            int q=a+c-n;
            // U=A union C is a labelled hit. A is inside T intersect U.
            // A has a points; B,C can overlap on at most b+c-15 positions.
            // Outside A every point in the intersection belongs to both B and C.
            for(W u:g[n]){
                W common=t&u;
                int s=weight(common);
                if(s<a||s>a+b+c-15)continue;
                pairs++;
                subsets(common,a,[&](W x){
                    ++tried;
                    W y0=t^x,z0=u^x;
                    if(!p&&!q){
                        if(a==b&&x>y0)return;
                        if(full(y0|z0))result(x,y0,z0);
                        return;
                    }
                    // Every box missed outside A has to receive one of p+q
                    // replacement points in A. Prune disjoint requirements.
                    W assigned=0;int k=0;
                    for(W r:cubes)if(!(r&(y0|z0))&&!(assigned&r)){
                        assigned|=x&r;
                        if(++k>p+q)return;
                    }
                    subsets(x,p,[&](W overlap_b){
                        W y=y0|overlap_b;
                        if(a==b&&x>y)return;
                        subsets(x,q,[&](W overlap_c){
                            W z=z0|overlap_c;
                            if(full(y|z))result(x,y,z);
                        });
                    });
                });
            }
        }
    }
};
}
int main(int argc,char**argv){
    std::vector<Root> roots;
    W r;int l;
    while(std::cin>>std::hex>>r>>std::dec>>l)roots.push_back({r,l});
    check(std::cin.eof());
    planes();Grid g;generate(g);orbits(roots,g);
    int start=argc>=2?std::stoi(argv[1]):0,stop=argc>=3?std::stoi(argv[2]):int(roots.size());
    check(start>=0&&stop<=int(roots.size()));
    for(int a=5;a<=8;a++)for(int b=8;b<=10;b++){
        if(a>b||a+b<15||a+b>17||(a+b==16&&a<7)||(a+b==17&&a<8))continue;
        int c=a+b==15?10:9;
        for(int i=start;i<stop;i++){
            auto t=roots[i].t;
            if(weight(t)>a+b)continue;
            Sweep f;f.triples(t,g,a,b,c);
            std::cout<<"S "<<a<<' '<<b<<' '<<c<<' '<<std::hex<<t<<std::dec
                    <<' '<<f.pairs<<' '<<f.tried<<' '<<f.hits<<' '<<f.solutions<<std::endl;
        }
    }
}
