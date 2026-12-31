// Boolean-cell search with a strict cap on the number of reachable codes.
// Input: n, w, persistent, target, maximum number of cells (0 = unlimited),
// number of XOR spaces, then one independent XOR basis per space.
// All nonzero OR masks (at least two writers) are admitted. The code
// returns the first strict improvement, or one exhaustion count per space.
#include <vector>
#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <stdexcept>
using std::vector;
static const int N=1024;
using u16=std::uint16_t;
int n,w,lamp,limit,budget,m,S;
void require(bool b){if(!b)throw std::runtime_error("invalid input or invariant");}
struct Partition {
    int count;
    u16 ends[N+1],ord[N];
    void split(const Partition& p,int a) {
        int k=0;
        ends[0]=0;
        for(int i=0;i<p.count;i++){
            int lo=p.ends[i],hi=p.ends[i+1],l=lo,h=hi;
            if(hi==lo+1){ord[lo]=p.ord[lo];ends[++k]=hi;continue;}
            for(int j=lo;j<hi;j++){
                int x=p.ord[j];
                if(x&a)ord[--h]=x;
                else ord[l++]=x;
            }
            if(lo<l&&l<hi){
                ends[++k]=l;
                if(k+p.count-i>=limit){count=limit;return;}
            }
            ends[++k]=hi;
        }
        count=k;
        require(k>p.count);
    }
};
struct Level {
    Partition cls;
    int notyet[N],count;
};
static Level lev[N+1];
static vector<int> basis, pick, answers;
static vector<int> choices[N],cover[N];
static int leftcount[N],blocked[N],wt[N],rank_;
static std::uint64_t visited,done;
bool search(int d) {
    ++visited;
    Level& x=lev[d];
    if(x.cls.count>=limit)return false;
    if(x.count==0){
        ++done;answers=pick;return true;
    }
    if(rank_+d==budget || x.cls.count+1>=limit)return false;
    int min=N+1,q=0;
    for(int i=0;i<x.count;i++){
        int h=x.notyet[i];
        if(leftcount[h]<min){
            q=h;min=leftcount[h];if(!min)return false;
        }
    }
    Level& y=lev[d+1];
    int z=0;
    for(int a:choices[q]){
        if(blocked[a])continue;
        blocked[a]=d+1;
        for(int b:cover[a])--leftcount[b];
        ++z;
        y.cls.split(x.cls,a);
        if(y.cls.count>=limit)continue;
        int l=0;
        for(int i=0;i<x.count;i++){
            int b=x.notyet[i];
            if((b&a)!=a)y.notyet[l++]=b;
        }
        y.count=l;
        pick.push_back(a);
        if(search(d+1))return true;
        pick.pop_back();
    }
    require(z==min);
    for(int a:choices[q]){
        if(blocked[a]!=d+1)continue;
        blocked[a]=0;
        for(int b:cover[a])++leftcount[b];
    }
    return false;
}
bool run() {
    visited=done=0;
    rank_=int(basis.size());
    // Form equivalence classes directly by parity words.
    vector<vector<int>> fibres(1<<rank_);
    for(int s=0;s<S;++s){
        int key=0;
        for(int x:basis)key=2*key+(wt[x&s]&1);
        fibres[key].push_back(s);
    }
    auto& p=lev[0].cls;
    p.count=0;p.ends[0]=0;
    int z=0;
    for(auto& v:fibres){
        require(!v.empty());
        for(int x:v)p.ord[z++]=x;
        p.ends[++p.count]=z;
    }
    if(p.count>=limit||rank_>budget)return false;
    // If X contains no OR cell, when the arrivals inside X are all
    // absent every outsider must be readable from some OR touching
    // that outsider only outside X. This already costs 2^(n-|X|).
    bool req[N]={};
    for(int x:fibres[0])if(x){
        if(lamp||(1<<(n-wt[x]))>=limit)req[x]=true;
        else for(int j=0;j<n;j++)if(!(x>>j&1))req[x|(1<<j)]=true;
    }
    vector<int> small;
    for(int h=1;h<S;h++)if(req[h]){
        bool skip=false;
        for(int y:small)if((h&y)==y){skip=true;break;}
        if(!skip)small.push_back(h);
    }
    for(int h=0;h<S;h++){choices[h].clear();cover[h].clear();blocked[h]=0;}
    for(int h:small){
        for(int a=h;a;a=(a-1)&h)if(wt[a]>=2&&wt[a]<=w){
            choices[h].push_back(a);
            cover[a].push_back(h);
        }
        leftcount[h]=int(choices[h].size());
    }
    lev[0].count=int(small.size());
    std::copy(small.begin(),small.end(),lev[0].notyet);
    pick.clear();
    return search(0);
}
int main(){
    require(std::scanf("%d %d %d %d %d %d",&n,&w,&lamp,&limit,&budget,&m)==6);
    require(1<=n&&n<=10&&w>=1&&w<=n&&(lamp==0||lamp==1)&&m>0);
    S=1<<n;
    require(limit>0&&limit<=S+1);
    if(!budget)budget=3*S;
    for(int i=1;i<S;i++)wt[i]=wt[i/2]+(i%2);
    for(int ix=0;ix<m;ix++){
        int r;
        require(std::scanf("%d",&r)==1&&0<=r&&r<=n);
        basis.clear();
        for(int j=0;j<r;j++){
            int a;require(std::scanf("%d",&a)==1&&a>0&&a<S&&wt[a]<=w);
            basis.push_back(a);
        }
        if(run()){
            std::printf("W %d %d",ix,lev[answers.size()].cls.count);
            for(int a:answers)std::printf(" %d",a);
            std::printf("\n");return 0;
        }
        std::printf("S %d %llu\n",ix,static_cast<unsigned long long>(visited));
        if(!(ix%32))std::fflush(stdout);
    }
    return 0;
}
