// All five axes have marginal profile (19,19,19,19).
// Search complementary pairs of small total score. A common order met
// by only one card on each side would omit two of the four drawers.
#include "grid.hpp"
using namespace G;
struct Row{
    Set a;
    int g;
    Profile p,shape;
    Grid priv;
    Row(const std::string& s,int h):a(parse(s)),g(h),p(margins(a)),shape(p){
        require(size(a)==38&&g==score(a));
        for(auto& r:shape)std::sort(r.begin(),r.end());
        std::sort(shape.begin(),shape.end());
        for(auto& q:orders){
            int n=common(a,q);
            require(n>0);
            if(n==1)priv.push_back(q);
        }
        require(!priv.empty());
    }
    Profile partner()const{
        Profile f=p;
        for(auto& r:f){
            for(auto& n:r)n=19-n;
            std::sort(r.begin(),r.end());
        }
        std::sort(f.begin(),f.end());
        return f;
    }
};
struct Group{
    W attempts=0,possible=0;
    void test(const Row& x,const Row& y,int i,int j){
        for(auto& d:perms){
            std::vector<P> options[4];
            bool live=true;
            for(int t=0;t<4;t++){
                for(auto& a:perms){
                    bool ok=true;
                    for(int v=0;v<4;v++)if(x.p[t][a[v]]+y.p[d[t]][v]!=19){ok=false;break;}
                    if(ok)options[t].push_back(a);
                }
                if(options[t].empty()){live=false;break;}
            }
            if(!live)continue;
            std::array<P,38> points;
            int t=0;
            for(int q=0;q<256;q++)if(in(y.a,q)){
                for(int z=0;z<4;z++)points[t][z]=(q>>(2*d[z]))&3;
                ++t;
            }
            require(t==38);
            for(auto& a:options[0])for(auto& b:options[1])for(auto& c:options[2]){
                Set u={};
                for(auto& r:points)u[r[3]]|=W(1)<<(a[r[0]]+4*b[r[1]]+16*c[r[2]]);
                for(auto& h:options[3]){
                    Set z;
                    for(int k=0;k<4;k++)z[h[k]]=u[k];
                    ++attempts;
                    bool ok=true;
                    for(auto& q:x.priv)if(common(q,z)<2){ok=false;break;}
                    if(!ok)continue;
                    ++possible;
                    std::cout<<"P "<<i<<' '<<j<<' ';emit(x.a);std::cout<<' ';emit(z);std::cout<<'\n';
                }
            }
        }
    }
};
int main(){
    std::vector<Row> data;
    std::map<Profile,std::vector<int>> buckets;
    std::string s;int g,n=0;
    while(std::cin>>s>>g){
        data.emplace_back(s,g);
        buckets[data.back().shape].push_back(n++);
    }
    require(std::cin.eof()&&!data.empty());
    W pairs=0,total=0,open=0;
    for(int i=0;i<n;i++){
        auto& a=data[i];
        if(a.g>5700)continue;
        for(int j:buckets[a.partner()]){
            auto& b=data[j];
            if(a.g+b.g>11400||a.g>b.g||(a.g==b.g&&j<i))continue;
            Group z;
            z.test(a,b,i,j);
            require(z.attempts);
            ++pairs;total+=z.attempts;open+=z.possible;
            std::cout<<"S "<<i<<' '<<j<<' '<<a.g<<' '<<b.g<<' '<<z.attempts<<' '<<z.possible<<'\n';
        }
    }
    std::cout<<"R "<<n<<' '<<pairs<<' '<<total<<' '<<open<<'\n';
}
