#ifndef CROSS_38_HPP
#define CROSS_38_HPP
#include "grid.hpp"
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <chrono>
namespace X {
using namespace G;
using Clock=std::chrono::steady_clock;
using Vec=std::vector<W>;
using Key=std::array<W,2>;
using T3=std::array<int,3>;
using Map=std::array<P,3>;
struct Hash{
    size_t operator()(const Key& k)const{
        W a=k[0]+0x9e3779b97f4a7c15ULL*k[1];
        a=(a^(a>>33))*0xff51afd7ed558ccdULL;
        return a^(a>>33);
    }
};
inline W one(W t){return t&-t;}
inline int bit(W t){return __builtin_ctzll(t);}
inline void unique(Vec& a){
    std::sort(a.begin(),a.end());
    a.erase(std::unique(a.begin(),a.end()),a.end());
}
inline int compressed(int x,int axis){
    int shift=axis*2;return (x&((1<<shift)-1))|((x>>(shift+2))<<shift);
}
inline int value(int x,int axis){return (x>>(axis*2))&3;}
inline int moved(int x,const Map& g){
    return g[0][value(x,0)]+g[1][value(x,1)]+g[2][value(x,2)];
}
struct Canon{
    Key result={}; Map to={};Vec seen;
    // Canonicalize a 3-dimensional multiset of points in two layers.
    // Keep all induced first layers under all ties. A single map back
    // suffices for the second pass because every tie was kept.
    Canon(W x,W y,bool gather){
        W both=x&y,any=x|y;
        int marg[3][4]={},fib[3][64]={};
        for(W s=any;s;s^=one(s)){
            int q=bit(s),v=1+bool(both&one(s));
            for(int i=0;i<3;i++){
                marg[i][value(q,i)]+=v;
                fib[i][q&~(3<<(2*i))]+=v;
            }
        }
        std::array<Key,4> shape[3]={};
        W weights[64]={};
        for(W s=any;s;s^=one(s)){
            int q=bit(s);
            T3 a;
            for(int i=0;i<3;i++)a[i]=10*marg[i][value(q,i)]+fib[i][q&~(3<<(2*i))];
            std::sort(a.begin(),a.end());
            W z=bool(both&one(s));
            for(int r:a)z=z*512+r;
            z*=0x9e3779b97f4a7c15ULL;z^=z>>28;z*=0xbf58476d1ce4e5b9ULL;
            weights[q]=z^(z>>31);
            for(int i=0;i<3;i++){
                Key& c=shape[i][value(q,i)];
                c[0]=marg[i][value(q,i)];
                c[1]+=weights[q];
            }
        }
        P options[3][24];
        int count[3]={};
        for(int i=0;i<3;i++){
            for(const P& p:perms)if(shape[i][p[0]]<=shape[i][p[1]]&&
                shape[i][p[1]]<=shape[i][p[2]]&&shape[i][p[2]]<=shape[i][p[3]]){
                P r;for(int j=0;j<4;j++)r[p[j]]=j;
                options[i][count[i]++]=r;
            }
            require(count[i]>0);
            std::sort(shape[i].begin(),shape[i].end());
        }
        int n=0;T3 coords[64];int mul[64];
        for(W s=any;s;s^=one(s)){
            int q=bit(s);
            coords[n]={value(q,0),value(q,1),value(q,2)};
            mul[n]=int(bool(x&one(s)))+2*int(bool(y&one(s)));
            n++;
        }
        T3 d={0,1,2};
        do{
            if(shape[d[0]]>shape[d[1]]||shape[d[1]]>shape[d[2]])continue;
            int k[3]={};for(int p=0;p<3;p++)k[d[p]]=2*p;
            for(int a=0;a<count[0];a++)for(int b=0;b<count[1];b++)for(int c=0;c<count[2];c++){
                Map g={options[0][a],options[1][b],options[2][c]};
                for(int j=0;j<3;j++)for(auto& z:g[j])z<<=k[j];
                W r=0,s=0;
                for(int i=0;i<n;i++){
                    auto v=coords[i];W p=W(1)<<(g[0][v[0]]+g[1][v[1]]+g[2][v[2]]);
                    if(mul[i]&1)r|=p;
                    if(mul[i]&2)s|=p;
                }
                Key u={r|s,r&s};
                if(!result[0]||u<result){result=u;to=g;seen.clear();}
                if(gather&&u==result){seen.push_back(r);seen.push_back(s);}
            }
        }while(std::next_permutation(d.begin(),d.end()));
        require(wt(result[0])==n&&wt(result[1])==wt(both));
    }
};
struct Axis{
    W part[4]={},word[4]={};
    int position[4][64]={};
    explicit Axis(const Set& t,int d){
        int id=0;
        for(int i=0;i<256;i++)if(in(t,i)){
            int p=value(i,d),q=compressed(i,d);
            part[p]|=W(1)<<id;
            word[p]|=W(1)<<q;
            position[p][q]=id++;
        }
        require(id==38);
    }
};
struct Index{
    std::unordered_map<Key,Vec,Hash> data;
    W added=0,entries=0;
    void append(const Set& t){
        for(int d=0;d<4;d++){
            Axis z(t,d);
            for(int i=0;i<4;i++)for(int j=0;j<i;j++){
                Canon q(z.word[i],z.word[j],true);
                auto& row=data[q.result];
                row.insert(row.end(),q.seen.begin(),q.seen.end());added+=q.seen.size();
            }
        }
    }
    void finish(){
        for(auto& q:data){unique(q.second);entries+=q.second.size();}
    }
    Vec choices(const Axis& z,int i,int j)const{
        Canon q(z.word[i],z.word[j],false);
        auto it=data.find(q.result);require(it!=data.end());
        W back[64]={};
        Vec out={0};
        for(W s=z.word[i]&z.word[j];s;s^=one(s)){
            int v=bit(s);int n=int(out.size());
            for(int k=0;k<n;k++){
                out.push_back(out[k]|(W(1)<<z.position[i][v]));
                out[k]|=W(1)<<z.position[j][v];
            }
        }
        for(int h:{i,j})for(W s=z.word[h];s;s^=one(s)){
            int v=bit(s);back[moved(v,q.to)]=W(1)<<z.position[h][v];
        }
        Vec ans;ans.reserve(out.size()*it->second.size());
        for(auto r:it->second){
            W y=0;
            for(W v=r&~q.result[1];v;v^=one(v))y|=back[bit(v)];
            for(auto x:out)ans.push_back(y|x);
        }
        W boundary=z.part[i]|z.part[j];
        require(!ans.empty());
        unique(ans);
        require(ans.size()==out.size()*it->second.size());
        require(std::binary_search(ans.begin(),ans.end(),z.part[i]));
        require(std::binary_search(ans.begin(),ans.end(),z.part[j]));
        for(auto r:ans)require(!(r&~boundary));
        return ans;
    }
};
const W all=(W(1)<<38)-1;
struct Pattern{
    W mask=0;
    Vec rows;
};
struct Direction{
    std::array<Pattern,4> leave;
    W total=0,choices=0,combinations=0;
    Direction(const Index& v,const Axis& z){
        Vec L[4][4];
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
            L[i][j]=v.choices(z,i,j);L[j][i]=L[i][j];
            choices+=L[i][j].size();
        }
        for(int i=0;i<4;i++){
            W m=z.part[i];
            for(int j=0;j<4;j++)if(j!=i){
                auto& p=L[i][j];
                std::sort(p.begin(),p.end(),[m](W a,W b){return (a&m)<(b&m);});
            }
            for(int j=0;j<4;j++)if(i!=j)for(int k=j+1;k<4;k++)if(k!=i){
                int l=6-i-j-k;
                auto& a=L[i][j];auto& b=L[i][k];
                size_t start=0;
                auto& h=leave[l];h.mask=all^z.part[l];
                for(auto p:a){
                    while(start<b.size()&&(b[start]&m)<(p&m))++start;
                    for(size_t y=start;y<b.size()&&(b[y]&m)==(p&m);y++){
                        ++combinations;
                        W r=p|b[y];
                        if(wt(r)<=20&&wt(h.mask^r)<=20)h.rows.push_back(r);
                    }
                }
            }
        }
        for(auto& q:leave){unique(q.rows);total+=q.rows.size();}
    }
};
}
#endif
