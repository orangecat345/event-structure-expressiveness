// Independent census for the eight-class X system. The only input is
// (cost ceiling, persistent clique ceiling, mode, two portable-score ceilings).
// We start from words. A block contains original grid cells. During a join
// we use an agenda of identifications and retain old target cell numbers.
// Pin counts restrict a partition search, never a persistent-separation test.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstdio>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <vector>
#include <cstdint>
using namespace std;
using Set=uint64_t;
using Row=array<int,8>;
using Record=array<int,6>;
inline Set b(int i){return Set(1)<<i;}
inline int pc(Set z){return __builtin_popcountll(z);}
inline int get(Set &z){int v=63-__builtin_clzll(z);z^=b(v);return v;}
int dest[8][4],yes[8],no[8];
int K,Max,port[2],mode;
uint64_t steps=0,ends=0,hits=0,roots=0,work=0;
map<Record,uint64_t> results;
struct Small{
    int allow,deny;
    int8_t next[8];
    void clear(){allow=deny=0;memset(next,-1,sizeof(next));}
};
struct Diagram{
    Small data[64];
    Set edges[64];
    int8_t id[64];
    Set live;
    int n,nlabels;
    void start(int size,int l){
        n=size;nlabels=l;live=~Set(0)>>(64-n);
        for(int i=0;i<n;i++){
            data[i].clear();id[i]=i;edges[i]=0;
        }
    }
    void edge(int x,int y){
        assert(x!=y);edges[x]|=b(y);edges[y]|=b(x);
    }
    // Given two copies, check for a common labelled image by taking the
    // least stable equivalence. No search bans or learnt edges are used.
    bool clash(int a,int c)const{
        struct V{int rep,y,z,step[8];}q[128];
        int nQ=0;
        int u[64];
        for(Set z=live;z;)u[get(z)]=nQ++;
        for(Set z=live;z;){
            int i=get(z);
            for(int off:{0,nQ}){
                V& v=q[off+u[i]];
                v.rep=off+u[i];v.y=data[i].allow;v.z=data[i].deny;
                for(int e=0;e<nlabels;e++){
                    int t=data[i].next[e];v.step[e]=t<0?-1:off+u[id[t]];
                }
            }
        }
        int relations[2048][2];int count=0,at=0;
        auto eq=[&](int x,int y){
            assert(count<2048);
            relations[count][0]=x;relations[count][1]=y;++count;
        };
        eq(u[a],u[c]+nQ);
        while(at<count){
            int x=relations[at][0],y=relations[at++][1];
            while(q[x].rep!=x)x=q[x].rep;
            while(q[y].rep!=y)y=q[y].rep;
            if(x==y)continue;
            q[x].y|=q[y].y;q[x].z|=q[y].z;
            if(q[x].y&q[x].z)return true;
            q[y].rep=x;
            for(int e=0;e<nlabels;e++){
                int& v=q[x].step[e],w=q[y].step[e];
                if(v<0)v=w;
                else if(w>=0&&v!=w)eq(v,w);
            }
        }
        return false;
    }
    void close(){
        for(Set w=live;w;){
            int a=get(w);
            for(Set z=w;z;){
                int c=get(z);
                if(!(edges[a]&b(c))&&clash(a,c))edge(a,c);
            }
        }
    }
    bool has(Set z,int k)const{
        if(k==1)return z!=0;
        while(pc(z)>=k){
            int i=get(z);
            if(has(z&edges[i],k-1))return true;
        }
        return false;
    }
    int rank(Set z)const{
        int x=0;
        while(has(z,x+1))++x;
        return x;
    }
    Set portable(int axis)const{
        int c=4<<(axis*4),d=8<<(axis*4);
        Set out=0;
        for(Set z=live;z;){
            int i=get(z);
            const auto&q=data[i];
            int v=q.next[axis*4+1],t=q.next[axis*4];
            bool blindE=(q.deny&(c|d)) || (v>=0 && ((data[id[v]].allow&c)||id[v]==i));
            bool blindD=(q.allow&c) || (t>=0 && ((data[id[t]].deny&c)||id[t]==i));
            if(blindE&&blindD)out|=b(i);
        }
        return out;
    }
};
struct Axis{
    Row word;
    Diagram d;
    int p;
};
vector<Axis> weak,strong;
set<Row> weakwords;
void line(Row &r,int size,int next){
    if(size<8){
        for(int a=0;a<=next;a++){
            r[size]=a;line(r,size+1,max(a+1,next));
        }
        return;
    }
    Axis t{};t.word=r;auto& q=t.d;
    q.start(next,4);
    for(int h=0;h<8;h++){
        auto& L=q.data[r[h]];
        L.allow|=yes[h];L.deny|=no[h];
        if(L.allow&L.deny)return;
        for(int j=0;j<4;j++)if(dest[h][j]>=0){
            int v=r[dest[h][j]];
            if(L.next[j]>=0&&L.next[j]!=v)return;
            L.next[j]=v;
        }
    }
    q.close();t.p=q.rank(q.live);
    assert(t.p>=2);
    if(t.p==2){weak.push_back(t);weakwords.insert(r);}else strong.push_back(t);
}
void inputs(){
    vector<string> h={"","b","d","c","da","ca","cb","cab"};
    for(int i=0;i<8;i++)for(int j=0;j<4;j++){
        char e='a'+j;string s=h[i]+e;
        if(s=="cba")s="cab";
        int k=find(h.begin(),h.end(),s)-h.begin();
        dest[i][j]=k==8?-1:k;
        if(h[i].find(e)==string::npos && (e=='c'||(e=='d'&&h[i].find('a')==string::npos))){
            if(k<8||s=="dac")yes[i]|=1<<j;else no[i]|=1<<j;
        }
    }
    Row x{};line(x,0,0);
    assert(weak.size()==38&&strong.size()==370);
}
int coord[8][8],nw[64];
Set forbid[64],startX,startY;
int lineflag(const Diagram& a,int h,int d){
    Row r{};int ids[64];int k=0;
    for(int i=0;i<8;i++){
        int q=a.id[d?coord[h][i]:coord[i][h]],p=0;
        while(p<k&&ids[p]!=q)++p;
        if(p==k)ids[k++]=q;
        r[i]=p;
    }
    return !weakwords.count(r);
}
int flags(const Diagram& g,int d){
    int m=0;
    for(int v:{2,7,4,1})m=2*m+lineflag(g,v,d);
    return m;
}
struct Table:Diagram{
    Set group[64],pins,denied[64];
    // Unify, propagating only transition constraints. Updates are stored
    // as grid cell numbers. id[] always translates to an active block.
    bool unify(int a,int c){
        int stack[1024],top=0;
        stack[top++]=64*a+c;
        while(top){
            int pair=stack[--top];
            int x=id[pair/64],y=id[pair%64];
            if(x==y)continue;
            if((edges[x]&b(y))||(denied[x]&group[y]))return false;
            if((pins&b(x))&&(pins&b(y)))return false;
            if((pins&b(y))||(!(pins&b(x))&&pc(group[y])>pc(group[x])))swap(x,y);
            for(Set z=group[y];z;)id[get(z)]=x;
            live^=b(y);group[x]|=group[y];denied[x]|=denied[y];
            data[x].allow|=data[y].allow;
            data[x].deny|=data[y].deny;
            if(data[x].allow&data[x].deny)return false;
            for(int j=0;j<8;j++){
                int8_t& v=data[x].next[j];
                int t=data[y].next[j];
                if(v<0)v=t;
                else if(t>=0&&id[v]!=id[t]){
                    assert(top<1024);
                    stack[top++]=64*v+t;
                }
            }
            for(Set z=(edges[y]&live)&~edges[x];z;)edge(x,get(z));
        }
        return true;
    }
    // Forward test by shared suffixes. This only underestimates separation.
    bool feasible(){
        bool changed=true;
        while(changed){
            changed=false;
            for(Set z=live;z;){
                int x=get(z);
                for(Set w=z&~edges[x];w;){
                    int y=get(w);
                    for(int j=7;j>=0;j--){
                        int v=data[x].next[j],t=data[y].next[j];
                        if(v>=0&&t>=0&&(edges[id[v]]&b(id[t]))){
                            edge(x,y);changed=true;break;
                        }
                    }
                }
            }
        }
        if(has(live,Max+1))return false;
        for(int i=0;i<2;i++)if(port[i]<9&&has(portable(i),port[i]+1))return false;
        // A terminal test is enough for the activation ban.
        if(mode==1&& (flags(*this,0)||flags(*this,1)))return false;
        return true;
    }
    void search(){
        if(++steps>4000000000ULL){puts("UNKNOWN");exit(2);}
        Set todo=live&~pins;
        if(!todo){
            ++ends;
            close();
            if(has(live,Max+1))return;
            int a=rank(portable(0)),c=rank(portable(1));
            if((port[0]<9&&a>port[0])||(port[1]<9&&c>port[1]))return;
            int x=flags(*this,1),y=flags(*this,0);
            ++results[{rank(live),pc(live),x,y,a,c}];++hits;
            return;
        }
        int score=-1000000,target=-1;
        Set choices=0,pack=0;
        int room=K-pc(pins);
        for(Set z=todo;z;){
            int i=get(z);
            Set free=pins&~edges[i];
            for(Set a=free;a;){
                int j=get(a);
                if(denied[i]&group[j])free&=~b(j);
            }
            if(!free){
                if(!room)return;
                pack|=b(i);
            }
            int s=nw[i]+pc(live&edges[i])-10*pc(free)+(!free?300:0);
            if(s>score){score=s;target=i;choices=free;}
        }
        int demand=0;
        while(pack){
            int i=get(pack);
            if(++demand>room)return;
            for(Set z=pack&~edges[i];z;){
                int j=get(z);
                if(!(denied[i]&group[j]))pack&=~b(j);
            }
        }
        if(room){
            pins|=b(target);search();pins^=b(target);
        }
        while(choices){
            ++work;
            Table child=*this;
            if(child.unify(target,get(choices)) && child.feasible())child.search();
        }
    }
};
void run(const Axis& x,const Axis& y){
    ++roots;
    Table g{};
    int W=x.d.n,H=y.d.n;
    g.start(W*H,8);
    startX=startY=0;
    for(int i=0;i<W;i++)for(int j=0;j<H;j++){
        int r=i*H+j;
        g.group[r]=b(r);g.denied[r]=0;
        if(!j)startX|=b(r);
        if(!i)startY|=b(r);
        auto& v=g.data[r];
        v.allow=x.d.data[i].allow|(y.d.data[j].allow<<4);
        v.deny=x.d.data[i].deny|(y.d.data[j].deny<<4);
        for(int h=0;h<4;h++){
            int f=x.d.data[i].next[h],t=y.d.data[j].next[h];
            if(f>=0)v.next[h]=f*H+j;
            if(t>=0)v.next[4+h]=i*H+t;
        }
        nw[r]=(i&&j)?0:50;
        for(auto h:v.next)if(h>=0)nw[r]+=10;
    }
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)coord[i][j]=x.word[i]*H+y.word[j];
    for(int i=0;i<g.n;i++)for(int j=0;j<i;j++){
        Set pair=b(i)|b(j);
        if((x.d.edges[i/H]&b(j/H))||(y.d.edges[i%H]&b(j%H)))g.edge(i,j);
        if((pair&startX)==pair||(pair&startY)==pair){
            g.denied[i]|=b(j);g.denied[j]|=b(i);
        }
    }
    g.pins=startY;
    if(!g.feasible())return;
    // Permanent pair bans may be inferred before the first decision.
    for(int i=g.n-1;i>0;i--)for(int j=i-1;j>=0;j--){
        if((g.edges[i]&b(j))||(g.denied[i]&b(j)))continue;
        Table trial=g;
        if(!trial.unify(i,j)||!trial.feasible()){
            g.denied[i]|=b(j);g.denied[j]|=b(i);
        }
    }
    g.search();
}
int main(int argc,char**argv){
    if(argc!=6)return 3;
    K=atoi(argv[1]);Max=atoi(argv[2]);mode=atoi(argv[3]);port[0]=atoi(argv[4]);port[1]=atoi(argv[5]);
    if(K<8||Max<4||mode<0||mode>2)return 3;
    if(mode<2&&port[0]!=port[1])return 3;
    inputs();
    if(mode>=2){
        for(auto& x:weak)for(auto& y:strong)run(x,y);
    }else{
        for(size_t i=0;i<weak.size();i++)for(size_t j=i;j<weak.size();j++)run(weak[i],weak[j]);
    }
    for(auto&e:results){
        for(int x:e.first)printf("%d ",x);
        printf("%llu\n",(unsigned long long)e.second);
    }
    printf("CENSUS roots=%llu nodes=%llu joins=%llu leaves=%llu accepted=%llu\n",
        (unsigned long long)roots,(unsigned long long)steps,(unsigned long long)work,
        (unsigned long long)ends,(unsigned long long)hits);
}
