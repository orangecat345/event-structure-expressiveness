// Bound the number of answers at fixed per-axis words.
// Build the product with three independent single-axis labels.
// The labels are computed from the local words, never supplied to the candidate.
#define main old_main
#include "replay.cpp"
#undef main
#include <tuple>
namespace {
using Labels=array<int,3>;
array<array<int,8>,50> next_local;
array<vector<int>,94> owner;
int initlocal;
void local_labels(){
    for(int b=0;b<50;b++)for(auto v:blocks[b])owner[v.first].push_back(b);
    for(auto &v:owner)demand(!v.empty()&&v.size()<=2,"bad local labels");
    initlocal=owner[0].front();
    for(int i=0;i<50;i++)for(int a=0;a<8;a++){
        vector<int> possible;
        bool started=false;
        for(auto v:blocks[i]){
            int z=folded[v.first].go[a];
            if(z<0)continue;
            auto& A=owner[z];
            if(!started){started=true;possible=A;continue;}
            possible.erase(remove_if(possible.begin(),possible.end(),
                           [&](int u){return find(A.begin(),A.end(),u)==A.end();}),possible.end());
        }
        demand(!started||!possible.empty(),"no update");
        next_local[i][a]=started?possible.front():-1;
    }
}
int orientation(Triple b,Labels L){
    int number=0;
    for(int i=0;i<3;i++){
        auto& a=owner[b[i]];
        demand(a.front()==L[i]||(a.size()==2&&a.back()==L[i]),"invalid local tag");
        number=number*2+(a.front()!=L[i]);
    }
    return number;
}
struct Entry {int physical,code; Labels local;};
void compare_traces(){
    vector<array<uint16_t,8>> seen(F*F*F);
    vector<Entry> q;
    q.reserve(1200000);
    uint64_t edges=0;
    auto add=[&](Triple b,int code,Labels L){
        int t=encode(b,F),z=orientation(b,L);
        auto& slots=own[t];int k=0;
        for(;k<slots.n&&slots.ids[k]!=code;k++){}
        demand(k<slots.n,"wrong support");
        if(!(seen[t][z]>>k&1)){seen[t][z]|=1<<k;q.push_back({t,code,L});}
    };
    add({0,0,0},own[0].ids[0],{initlocal,initlocal,initlocal});
    for(size_t j=0;j<q.size();j++){
        auto u=q[j];auto b=decode(u.physical,F);
        for(int i=0;i<3;i++)for(int h=0;h<8;h++){
            int y=folded[b[i]].go[h];
            if(y<0)continue;
            auto c=b;c[i]=y;
            auto labels=u.local;labels[i]=next_local[labels[i]][h];
            add(c,upd[u.code][8*i+h],labels);
            ++edges;
        }
    }
    int bound=0;uint64_t states=0;map<int,int> hist;
    for(int k=0;k<F*F*F;k++){
        const auto b=decode(k,F);
        int expected=1;
        for(int i:b)expected*=int(owner[i].size());
        int m=0;
        for(int v:seen[k]){
            if(!v)continue;
            int n=0;for(;v;v>>=1)n+=v&1;
            ++m;++hist[n];states+=n;bound=max(bound,n);
        }
        demand(m==expected,"unreached local combination");
    }
    demand(q.size()==states,"size mismatch");
    cout<<"{\"states\":"<<states<<",\"edges\":"<<edges<<",\"limit\":"<<bound<<",\"distribution\":{";
    bool first=true;for(auto p:hist){cout<<(first?"":",")<<"\""<<p.first<<"\":"<<p.second;first=false;}
    cout<<"}}\n";
}
}
int main(int argc,char** argv){
    demand(argc==3||argc==4,"usage liftcount.exe mode.txt grid.txt [--thin]");
    thin=argc==4&&string(argv[3])=="--thin";
    local();read_inputs(argv[1],argv[2]);demand(machine(),"bad machine");
    local_labels();compare_traces();return 0;
}
