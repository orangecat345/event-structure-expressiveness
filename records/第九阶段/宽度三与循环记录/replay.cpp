// A checker independent of the search and the original controller generator.
// Usage: replay.exe mode.txt [grid.txt] [--named] [--report j k l] [--export file]
// mode.txt: 50 groups, each a list of (folded id, binary chunk index).
// grid: 9^3 lines; each line is group-class triple, length, cube masks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
namespace {
void demand(bool yes, const char* msg){if(!yes)throw runtime_error(msg);}
constexpr int F=94, R=272;
using Triple=array<int,3>;
int encode(Triple t,int n){return (t[0]*n+t[1])*n+t[2];}
Triple decode(int z,int n){return {z/(n*n),(z/n)%n,z%n};}
int cnt(int m){return (m&1)+((m>>1)&1);}
struct State {int x,y,idx,obs; array<int,12> go;};
struct Fold {int output=-1,count=0,actions=0;array<int,8> go;};
vector<State> named;array<Fold,F> folded;
Triple reports{},order{0,1,2}; // internal index -> external port
bool thin=false;
int registered[F]={},early[F]={};
int observation(Triple t){
    int result=0;
    for(int i=0;i<3;i++){
        result=result*128+folded[t[i]].output+16*(registered[t[i]]&reports[i]);
    }
    return result;
}
int rmap[8][256];
int typ(int a){return a>=8?a-4:a/2;}
int block(int y){
    int b=0;
    const int spec[4]={7,3,5,6};
    for(int i=0;i<4;++i)if(y>>(2*i)&3)b|=spec[i];
    return b;
}
int type_index(int x,int y){
    int t=0;
    for(int i=0;i<4;++i)t=3*t+cnt(y>>(2*i));
    return x*81+t;
}
void local(){
    map<int,int> vals;
    for(int x=0;x<8;++x)for(int y=0;y<256;++y)if(!(x&block(y))){
        vals[type_index(x,y)]=0;
        rmap[x][y]=int(named.size());
        named.push_back(State{x,y,-1,(7^(x|block(y)))+8*(x==7),{}});
    }
    demand(vals.size()==F&&named.size()==R,"domain");
    int j=0;for(auto &p:vals)p.second=j++;
    for(auto &s:named)s.idx=vals.at(type_index(s.x,s.y));
    for(auto &s:named){
        int x=s.x,y=s.y;
        registered[s.idx]=x;early[s.idx]=x && y;
        s.go.fill(-1);
        for(int a=0;a<8;++a)if(y>>a&1)s.go[a]=rmap[x][y^(1<<a)];
        for(int a=0;a<3;++a)if(s.obs>>a&1)s.go[8+a]=rmap[x|(1<<a)][y];
        if(x==7)s.go[11]=rmap[0][255];
        Fold t;
        t.go.fill(-1);t.output=s.obs;
        for(int a=0;a<12;++a)if(s.go[a]>=0){
            ++t.actions;
            int& h=t.go[typ(a)];int v=named[s.go[a]].idx;
            demand(h==-1||h==v,"same class targets");
            h=v;
        }
        Fold& u=folded[s.idx];
        if(!u.count)u=t;
        demand(t.output==u.output&&t.go==u.go&&t.actions==u.actions,"bad quotient");
        ++u.count;
    }
}
using Items=vector<pair<int,int>>;
array<Items,50> blocks;
map<Triple, vector<int>> grid;
vector<vector<int>> supports;
vector<Triple> parent;
int kind(int a){
    if(a==23)return 20;
    if(a==25)return 24;
    if(a==19||a==20||a==21||a==24||a==28||a==29||a==31||a==33)return a;
    return -1;
}
int axis_kind(int a,int d){
    if(d || !thin)return kind(a);
    if(a==21 || a==28 || a==24 || a==25)return kind(a);
    if(a==31)return 20;
    return -1;
}
vector<int> rule(Triple g){
    if(grid.empty()){
        vector<int> res{254};
        for(int i=0;i<3;++i){
            if(g[i]==31||g[i]==33) res.push_back(array<int,3>{15,51,85}[i]);
            else if(g[i]!=28&&g[i]!=29)return {255};
        }
        return res;
    }
    return grid.at(g);
}
struct Slot{int n=0;array<int,12> ids={};};
vector<Slot> own(F*F*F);
void read_inputs(string mode,string other){
    ifstream f(mode);
    for(auto &b:blocks){
        int n=-1;f>>n;demand(n>=1&&n<=4,"mode");
        for(int j=0;j<n;++j){
            int u=-1,v=-1;f>>u>>v;
            demand(u>=0&&u<F&&v>=0&&v<=1,"invalid member");
            b.emplace_back(u,v);
        }
    }
    if(!other.empty()){
        ifstream g(other);int a,b,c,n;
        while(g>>a>>b>>c>>n){
            auto& v=grid[{a,b,c}];
            demand(v.empty() && n>=1 && n<=32,"bad group");
            for(int j=0;j<n;++j){int w=0;g>>w;demand(w>0&&w<=255,"bad mask");v.push_back(w);}
        }
        demand(grid.size()==729,"incomplete grid");
    }
    array<vector<Items>,3> rows;
    for(int k=0;k<3;++k){
        for(auto &b:blocks){
            Items v;
            for(auto e:b)if(!early[e.first] || !(registered[e.first]&reports[k]))v.push_back(e);
            demand(!v.empty(),"lost block");
            rows[k].push_back(v);
        }
        if(!k && thin){
            // Basis 556. Remove the second occurrence of 1120, and split the dual 1220/2112.
            demand(rows[0][29]==Items{{42,0},{59,1}} && rows[0][33]==Items{{51,0},{68,1}},"thin mode");
            rows[0][29]={{59,0}};rows[0][33]={{51,0}};rows[0].push_back({{68,0}});
        }
        for(int e=0;e<F;++e)if(early[e] && (registered[e]&reports[k]))rows[k].push_back({{e,0}});
    }
    for(int a=0;a<int(rows[0].size());++a)for(int b=0;b<int(rows[1].size());++b)
    for(int c=0;c<int(rows[2].size());++c){
        for(auto m:rule({axis_kind(a,0),axis_kind(b,1),axis_kind(c,2)})){
            int code=int(supports.size());
            vector<int> line;
            for(auto x:rows[0][a])for(auto y:rows[1][b])for(auto z:rows[2][c]){
                int k=4*x.second+2*y.second+z.second;
                if(!((m>>k)&1))continue;
                int p=encode({x.first,y.first,z.first},F);
                line.push_back(p);
                auto& t=own[p];
                demand(t.n<12,"more than twelve cover slots");
                t.ids[t.n++]=code;
            }
            demand(line.size()>0,"unused mask");
            supports.push_back(line);parent.push_back({a,b,c});
        }
    }
    for(auto& t:own)demand(t.n>=1,"uncovered cut");
}
vector<array<int,24>> upd;
vector<int> answers;
bool machine(){
    upd.resize(supports.size());answers.resize(supports.size(),-1);
    int errors=0,pairwise=0;
    for(int c=0;c<(int)supports.size();++c){
        array<Slot,24> options{};
        array<bool,24> set{};
        upd[c].fill(-1);
        for(int s:supports[c]){
            auto xyz=decode(s,F);
            int o=observation(xyz);
            demand(answers[c]<0||answers[c]==o,"readout");answers[c]=o;
            for(int i=0;i<3;++i)for(int a=0;a<8;++a){
                int y=folded[xyz[i]].go[a];if(y<0)continue;
                auto post=xyz;post[i]=y;
                auto& slots=own[encode(post,F)];
                auto& dst=options[8*i+a];
                if(!set[8*i+a]){dst=slots;set[8*i+a]=true;continue;}
                int p=0;
                for(int j=0;j<dst.n;++j)
                    for(int l=0;l<slots.n;++l)if(dst.ids[j]==slots.ids[l]){dst.ids[p++]=dst.ids[j];break;}
                dst.n=p;
            }
        }
        for(int k=0;k<24;++k)if(set[k]){
            if(options[k].n<1){
                vector<Slot> family;
                for(int s:supports[c]){
                    auto u=decode(s,F);int y=folded[u[k/8]].go[k%8];if(y<0)continue;
                    u[k/8]=y;family.push_back(own[encode(u,F)]);
                }
                bool allpairs=true;
                for(auto& a:family)for(auto& b:family){
                    bool ok=false;
                    for(int i=0;i<a.n;++i)for(int j=0;j<b.n;++j)if(a.ids[i]==b.ids[j])ok=true;
                    allpairs&=ok;
                }
                if(!errors || (allpairs&&!pairwise)){
                    if(allpairs)cerr<<"pairwise ";
                    auto g=parent[c];
                    cerr<<"counterexample: code="<<c<<", groups="<<g[0]<<","<<g[1]<<","<<g[2]
                        <<", axis="<<k/8<<", action="<<k%8<<"\n";
                    for(int s:supports[c]){
                        auto u=decode(s,F);int y=folded[u[k/8]].go[k%8];if(y<0)continue;
                        cerr<<"  ("<<u[0]<<","<<u[1]<<","<<u[2]<<") ->";u[k/8]=y;
                        auto& t=own[encode(u,F)];for(int j=0;j<t.n;++j)cerr<<" "<<t.ids[j];
                        cerr<<"\n";
                    }
                }
                ++errors;if(allpairs)++pairwise;
            }else upd[c][k]=options[k].ids[0];
        }
    }
    if(errors)cout<<"{\"candidate\":"<<supports.size()<<",\"empty_targets\":"<<errors<<",\"pairwise_only\":"<<pairwise<<"}\n";
    return !errors;
}
struct Counts{
    int used=0,width=0,cuts=0,pairs=0;uint64_t edges=0;
    array<int,13> hist{};
    bool operator==(Counts t)const{
        return used==t.used&&width==t.width&&cuts==t.cuts&&pairs==t.pairs&&edges==t.edges&&hist==t.hist;
    }
};
template<bool Named> Counts replay(){
    const int r=Named?R:F;
    const int stride[3]={r*r,r,1};
    const int n=r*r*r;
    vector<uint16_t> seen(n,0);
    vector<uint8_t> used(supports.size(),0);
    vector<uint32_t> q;q.reserve(n+n/3);
    auto add=[&](int s,int t,int c){
        auto& z=own[t];
        int k=0;while(k<z.n&&z.ids[k]!=c)++k;
        demand(k<z.n,"legal edge escaped support");
        if(!(seen[s]>>k&1)){
            seen[s]|=1<<k;
            q.push_back((uint32_t(s)<<4)|k);used[c]=1;
        }
    };
    add(0,0,own[0].ids[0]);
    Counts tally;
    for(size_t j=0;j<q.size();++j){
        int s=q[j]>>4;auto a=decode(s,r);auto b=a;
        if(Named)for(auto& i:b)i=named[i].idx;
        int t=encode(b,F);
        int code=own[t].ids[q[j]&15];
        int o=observation(b);
        demand(o==answers[code],"wrong reachable answer");
        int mult=1;
        if(!Named)for(int i:b)mult*=folded[i].count;
        tally.pairs+=mult;
        for(int i=0;i<3;++i){
            if(!Named)tally.edges+=mult*folded[b[i]].actions;
            for(int h=0;h<(Named?12:8);++h){
                int x=Named?named[a[i]].go[h]:folded[a[i]].go[h];if(x<0)continue;
                int y=Named?named[x].idx:x;
                int k=upd[code][8*i+(Named?typ(h):h)];
                demand(k>=0,"unimplemented call");
                if(Named)++tally.edges;
                add(s+stride[i]*(x-a[i]),t+(i==0?F*F:i==1?F:1)*(y-b[i]),k);
            }
        }
    }
    tally.used=count(used.begin(),used.end(),1);
    for(int s=0;s<n;++s){
        demand(seen[s]!=0,"unreached physical cut");
        int m=0;for(int v=seen[s];v;v>>=1)m+=v&1;
        int w=1;
        if(!Named)for(int i:decode(s,F))w*=folded[i].count;
        tally.hist[m]+=w;
        tally.width=max(tally.width,m);tally.cuts+=w;
    }
    return tally;
}
}
void export_to(const string& path){
    ofstream out(path,ios::binary);
    demand(bool(out),"cannot create output");
    auto put=[&](int x){
        uint32_t v=uint32_t(x);
        for(int i=0;i<4;i++)out.put(char((v>>(8*i))&255));
    };
    out.write("GES1",4);put(int(upd.size()));put(own[0].ids[0]);
    Triple ext{};
    for(int i=0;i<3;i++)ext[order[i]]=i;
    for(int i:ext)put(reports[i]);
    for(int c=0;c<int(upd.size());c++){
        int ans=0;
        for(int i:ext)ans=128*ans+((answers[c]>>(7*(2-i)))&127);
        put(ans);
        for(int i:ext)for(int a=0;a<8;a++)put(upd[c][8*i+a]);
    }
    out.close();demand(bool(out),"table write");
}
int main(int argc,char** argv){
    demand(argc>1,"specify mode.txt");bool exact=false;string other;
    string export_path;
    for(int i=2;i<argc;++i){
        string arg=argv[i];
        if(arg=="--named")exact=true;
        else if(arg=="--thin")thin=true;
        else if(arg=="--report"){
            demand(i+3<argc,"missing report mask");
            for(int& r:reports){r=stoi(argv[++i]);demand(0<=r&&r<8,"report mask");}
        }else if(arg=="--order"){
            demand(i+3<argc,"missing axis permutation");
            for(int& r:order)r=stoi(argv[++i]);
            Triple q=order;sort(q.begin(),q.end());demand(q==Triple{0,1,2},"invalid axis order");
        }else if(arg=="--export"){
            demand(i+1<argc,"missing file");export_path=argv[++i];
        }else{demand(other.empty(),"unexpected option");other=arg;}
    }
    Triple incoming=reports;
    for(int i=0;i<3;i++)reports[i]=incoming[order[i]];
    local();read_inputs(argv[1],other);
    if(!machine())return 2;
    auto t=replay<false>();
    if(exact)demand(replay<true>()==t,"named check disagrees");
    if(!export_path.empty()){
        demand(t.used==int(upd.size()),"unreachable codes in export");
        export_to(export_path);
    }
    cout<<"{\"proposed\":"<<supports.size()<<",\"codes\":"<<t.used<<",\"width\":"<<t.width
        <<",\"cuts\":"<<t.cuts<<",\"pairs\":"<<t.pairs<<",\"edges\":"<<t.edges
        <<",\"named\":"<<(exact?"true":"false")<<",\"histogram\":{";
    bool first=true;
    for(int i=1;i<=t.width;++i)if(t.hist[i]){
        cout<<(first?"":",")<<"\""<<i<<"\":"<<t.hist[i];first=false;
    }
    cout<<"}}\n";
    return 0;
}
