// Rooted grids with an optional ban on activating either of the two axes.
// Reuse labelled propagation on the old reduced specification.
// paired.py extracts the old grid definitions, leaving out its main.
#include "grid_core.inc"
#include <array>
#include <map>
using namespace std;

namespace Audit {
int strongLimit[2]={99,99};
Word noE[2],noD[2],yesC[2],noC[2];
int quiet=0;
int mode=0;
int activeBan=0;  // bit i means no three-clique on any line parallel to i
int constraint=0;

Word nope[64]={}; // fixed bans on identifying vertices. Not graph edges!
vector<Axis> rows;
vector<vector<pair<int,int>>> allTests;
vector<array<pair<int,int>,3>> tests;
vector<int> direction;
uint64_t visits,joins,completed,shapes;
map<array<int,6>,uint64_t> results;
uint64_t matches=0;
int cell[8][8];

void initializeMasks(const Axis& a,const Axis& b){
    tests.clear();direction.clear();
    for(int d=0;d<2;d++) if(activeBan>>d&1){
        auto& old=(d?b:a);
        for(int c=0;c<(d?a.n:b.n);c++){
            auto name=[&](int v){int t=old.s[v]-'0';return d?t*a.n+c:t+c*a.n;};
            // A legal partition with persistent clique >=3 contains one
            // of the minimal closed sets specified at input.
            for(auto& pattern: allTests){
                array<pair<int,int>,3> T{};
                int at=0;
                for(auto e:pattern){
                    if(name(e.first)==name(e.second))continue;
                    T[at++]={name(e.first),name(e.second)};
                }
                if(at==0)abort();
                while(at<3){T[at]=T[0];at++;}
                tests.push_back(T);direction.push_back(1<<d);
            }
        }
    }
}

bool checkOld(const State& s){
    if(!activeBan)return false;
    for(auto& T:tests){
        bool forced=true;
        for(auto& e:T)if(s.find(e.first)!=s.find(e.second)){forced=false;break;}
        if(forced)return true;
    }
    return false;
}
int activation(const State& s,int src){
    int m=0;
    for(int h:{2,7,4,1}){
        m*=2;
        auto at=[&](int y){return s.find(src?cell[y][h]:cell[h][y]);};
        for(auto& test:allTests){
            bool yes=true;
            for(auto& p:test)if(at(p.first)!=at(p.second)){yes=false;break;}
            if(yes){m++;break;}
        }
    }
    return m;
}
void rejectPair(int i,int j){
    nope[i]|=bit(j);nope[j]|=bit(i);
}
bool rejects(const State&s){
    for(Word w=s.alive;w;){
        int i=take(w);Word line=s.members[i];
        if(line==bit(i))continue;
        for(Word z=line;z;){
            int j=take(z);
            if(nope[j]&z)return true;
        }
    }
    return false;
}
Word conflictMap(const State&s,int i){
    Word S=s.bad[i];
    for(Word y=s.members[i];y;)S|=nope[take(y)];
    Word F=S&s.alive;
    for(Word w=s.alive&~F;w;){
        int j=take(w);
        if(s.members[j]&S)F|=bit(j);
    }
    return F;
}

void rawMasks(Axis a,Axis b){
    for(int d=0;d<2;d++){
        auto& t=d?b:a;
        int m=d?a.n:b.n;
        auto at=[&](int h,int k){int x=t.s[h]-48;return d?x*a.n+k:k*a.n+x;};
        yesC[d]=noC[d]=noD[d]=noE[d]=0;
        for(int k=0;k<m;k++){
            yesC[d]|=bit(at(0,k))|bit(at(4,k));
            noC[d]|=bit(at(1,k))|bit(at(2,k));
            noE[d]|=bit(at(3,k))|bit(at(6,k));
        }
        noD[d]=yesC[d];noE[d]|=noC[d];
    }
}
Word strongSet(const State& s,int d){
    Word S=0;
    for(Word z=s.alive;z;){
        int i=take(z);
        Word f=s.members[i];
        int a=s.next[i][4*d],b=s.next[i][4*d+1];
        bool u=(f&noE[d])|| (b>=0 && ((s.members[b]&yesC[d]) || i==b));
        bool v=(f&noD[d])|| (a>=0 && ((s.members[a]&noC[d]) || i==a));
        if(u&&v)S|=bit(i);
    }
    return S;
}
bool forbiddenStrong(const State& s){
    for(int d=0;d<2;d++)if(strongLimit[d]<9){
        Word z=strongSet(s,d);
        if(s.clique(z,strongLimit[d]+1))return true;
    }
    return false;
}
void recurse(State& s){
    visits++;
    if(visits>maxnodes){
        printf("INCOMPLETE %llu\n",(unsigned long long)visits);exit(2);
    }
    Word free=s.alive&~s.keep;
    if(!free){
        ++completed;
        if(s.stronger()||forbiddenStrong(s))return;
        auto rank=[&](Word v){int r=0;while(s.clique(v,r+1))r++;return r;};
        array<int,6> key={rank(s.alive),__builtin_popcountll(s.alive),
            activation(s,0),activation(s,1),
            rank(strongSet(s,0)),rank(strongSet(s,1))};
        ++results[key];++matches;
        return;
    }
    int best=-1,score=-1000000;
    Word opts=0;
    int left=cap-__builtin_popcountll(s.keep);
    if(left<0)return;
    Word extra=0;
    for(Word w=free;w;){
        int i=take(w);
        Word impossible=conflictMap(s,i),choices=s.keep&~impossible;
        if(!choices){
            extra|=bit(i);
            if(!left)return;
        }
        int z=mx[i]+__builtin_popcountll(impossible)-9*__builtin_popcountll(choices)
                 +(!choices?1000:0);
        if(z>score){best=i;score=z;opts=choices;}
    }
    if(extra){
        // A greedy packing of compulsory extra blocks (one per unmergeable cell).
        int k=0;
        while(extra){
            int i=take(extra);
            extra&=conflictMap(s,i);
            if(++k>left)return;
        }
    }
    bool pushFirst=!opts || (left>0 && left*3>=__builtin_popcountll(free));
    auto pin=[&](){
        if(!left)return;
        s.keep|=bit(best);
        recurse(s);
        s.keep^=bit(best);
    };
    if(pushFirst)pin();
    while(opts){
        int i=take(opts);
        State h=s;
        ++joins;
        if(!h.join(i,best)||rejects(h)||checkOld(h))continue;
        if(h.prune()||forbiddenStrong(h))continue;
        recurse(h);
    }
    if(!pushFirst)pin();
}
void initial(State& s,Axis a,Axis b){
    for(int i=0;i<n;i++)nope[i]=0;
    for(size_t k=0;k<tests.size();k++)if(direction[k]&activeBan){auto& t=tests[k];if(t[0]==t[1]&&t[0]==t[2])rejectPair(t[0].first,t[0].second);}
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        Word pairMask=bit(i)|bit(j);
        if((pairMask&axis0)==pairMask ||(pairMask&axis1)==pairMask ||(s.bad[i]&bit(j)))rejectPair(i,j);
    }
    // Any cross-context equality for one of these pairs certifies a
    // code permanently separated from every empty and d row of that axis.
    constexpr int danger[8][2]={{0,5},{1,5},{2,5},{3,4},{4,6},{1,7},{2,7},{-1,-1}};
    for(int d=0;d<2;d++) if(quiet>>d&1){
        auto& t=d?b:a;
        int m=d?a.n:b.n;
        auto at=[&](int h,int k){int x=t.s[h]-48;return d?x*a.n+k:k*a.n+x;};
        for(auto& r:danger){
            if(r[0]<0)break;
            for(int x=0;x<m;x++)for(int y=0;y<m;y++)rejectPair(at(r[0],x),at(r[1],y));
        }
    }
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(nope[i]&bit(j))){
        State h=s;
        if(!h.join(i,j)||rejects(h)||checkOld(h)||h.prune()||forbiddenStrong(h)){
            rejectPair(i,j);
        }
    }
    // A reverse pass also uses the forbidden pairs found above.
    for(int i=n-1;i>=0;i--)for(int j=i-1;j>=0;j--)if(!(nope[i]&bit(j))){
        State h=s;
        if(!h.join(i,j)||rejects(h)){rejectPair(i,j);}
    }
}
void inspect(int x,int y){
    auto a=rows[x],b=rows[y];
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)cell[i][j]=(a.s[i]-48)+a.n*(b.s[j]-48);
    State s{};
    s.init(a,b);
    initializeMasks(a,b);
    rawMasks(a,b);
    initial(s,a,b);
    ++shapes;
    for(int i=0;i<n;i++)if(nope[i]&bit(i))return;
    return recurse(s);
}
}
int main(int argc,char**argv){
    using namespace Audit;
    if(argc!=6)return 3;
    cap=atoi(argv[1]);limit=atoi(argv[2]);mode=atoi(argv[3]);
    if(mode<0||mode>2||cap<8||limit<4)return 3;
    activeBan=mode==1?3:0;
    maxnodes=4000000000ULL;
    for(int i=0;i<2;i++){
        strongLimit[i]=atoi(argv[4+i]);
        if(!strongLimit[i])quiet|=1<<i;
    }
    int size;
    if(scanf("%d",&size)!=1||size<38||size>408)return 3;
    rows.resize(size);
    for(auto& a:rows)a.read();
    if(scanf("%d",&constraint)!=1||constraint!=15)return 3;
    for(int i=0;i<constraint;i++){
        int n;
        if(scanf("%d",&n)!=1||n<=0||n>3)return 3;
        vector<pair<int,int>> st;
        for(int k=0;k<n;k++){
            int a,b;
            if(scanf("%d%d",&a,&b)!=2)return 3;
            st.push_back({a,b});
        }
        allTests.push_back(st);
    }
    if(size!=(mode==2?408:38))return 3;
    if(mode!=2&&strongLimit[0]!=strongLimit[1])return 3;
    for(int x=0;x<38;x++)for(int y=(mode==2?38:x);y<size;y++)inspect(x,y);
    for(const auto&e:results){
        for(int v:e.first)printf("%d ",v);
        printf("%llu\n",(unsigned long long)e.second);
    }
    printf("CENSUS roots=%llu nodes=%llu joins=%llu leaves=%llu accepted=%llu\n",
           (unsigned long long)shapes,(unsigned long long)visits,(unsigned long long)joins,
           (unsigned long long)completed,(unsigned long long)matches);
}
