#include <algorithm>
#include <array>
#include <iostream>
#include <cstdint>
#include <vector>
#include <string>
#include <stdexcept>
#include <map>
using W=std::uint64_t;
using P=std::array<int,4>;
using Block=std::array<P,4>;
void need(bool b){if(!b)throw std::invalid_argument("invalid case");}
struct Census{
    std::vector<P> good[66];
    bool ok[66][30][30][30]={};
    W n=0,v=0,w=0;
    int N;
    bool valid(P p){
        int t=0;for(auto a:p)t+=a;
        if(t<35||t>N-35)return false;
        std::sort(p.begin(),p.end());
        int x=p[0],y=p[1],z=p[2];
        if(x+y<15||x+y+z<25)return false;
        if(x+y+z==25&&!(x==6&&y==9&&z==10))return false;
        if(t==35&&p!=P{6,9,10,10})return false;
        if(t<=38){
            // Every cover contains a minimal subcover, with extra
            // occurrences allowed in any layer.
            for(int k=35;k<=t;k++)for(auto q:good[k])
                if(q[0]<=x&&q[1]<=y&&q[2]<=z&&q[3]<=p[3])return true;
            return false;
        }
        return true;
    }
    bool test(int a,int b,int c,int d){
        int t=a+b+c+d;
        if(t<35||t>N-35)return false;
        return a<30&&b<30&&c<30?ok[t][a][b][c]:valid({a,b,c,d});
    }
    bool both(const P& x,const P& y){
        return test(x[0]+y[0],x[1]+y[1],x[2]+y[2],x[3]+y[3]);
    }
    static Block norm(Block v){
        Block best=v;
        for(int i:{0,1}){
            auto z=v;
            if(i==1)for(int a=0;a<4;a++)for(int b=0;b<a;b++)std::swap(z[a][b],z[b][a]);
            for(int x=0;x<2;x++){
                std::swap(z[1],z[2]);
                for(int y=0;y<2;y++){
                    for(auto& p:z)std::swap(p[1],p[2]);
                    if(z<best)best=z;
                }
            }
        }
        return best;
    }
    void run(int val){
        N=val;
        for(int r=35;r<=N-35;r++)for(int a=0;a<30;a++)
            for(int b=0;b<30&&a+b<=r;b++)for(int c=0;c<30&&a+b+c<=r;c++)
                ok[r][a][b][c]=valid({a,b,c,r-a-b-c});
        for(int r=15;r<=N-60;r++)for(int s=15;s<=N-45-r;s++)
        for(int f=1;f<r;f++)for(int i=std::max(1,15-f);i<=std::min(s-1,r+s-f-15);i++){
            int g=r-f,j=s-i;
            if(f>g||f>i||f>j)continue;
            int minL=std::max(1,15-f);
            int cap=N-r-s;
            for(int x=15;x<=cap-30;x++)for(int y=15;y<=cap-15-x;y++){
                int q=cap-x-y;
                if(x<y||q<minL+3)continue;
                if(!test(y,f+i,g+j,0)||!test(x,f+g,i+j,0))continue;
                for(int l=minL;l<=q-3;l++)
                for(int d=1;d<=q-l-2;d++)
                for(int k=1;k<=q-l-d-1;k++){
                    int a=q-d-k-l;
                    for(int b=1;b<x;b++){
                        int c=x-b;
                        if(!test(b+d,f,i,l)||!test(c+d,g,j,l))continue;
                        for(int e=1;e<y;e++){
                            int h=y-e;
                            if(!test(e+k,f,g,l)||!test(h+k,i,j,l))continue;
                            ++n;
                            Block m={P{a,b,c,d},P{e,f,g,0},P{h,i,j,0},P{k,0,0,l}};
                            if(!both(m[0],m[1])||!both(m[0],m[2])||!both(m[0],m[3]))continue;
                            if(!test(a+b,e+f,h+i,k)||!test(a+c,e+g,h+j,k)||!test(a+d,e,h,k+l))continue;
                            ++v;
                            // Normalize the two central rows and columns and transpose.
                            auto z=norm(m);
                            ++classes[z];++w;
                        }
                    }
                }
            }
        }
        for(auto& p:classes){
            std::cout<<"G "<<N;
            for(auto row:p.first)for(int a:row)std::cout<<" "<<a;
            std::cout<<"\n";
        }
        std::cout<<"S "<<N<<" "<<n<<" "<<v<<" "<<w<<" "<<classes.size()<<"\n";
    }
    std::map<Block,int> classes;
};
int main(int argc,char**argv){
    int limit=argc<2?85:std::stoi(argv[1]);
    need(83<=limit&&limit<=85);
    int n;
    std::vector<std::array<int,5>> a;
    while(std::cin>>n){
        std::array<int,5> h;h[0]=n;
        for(int i=1;i<5;i++)std::cin>>h[i];
        a.push_back(h);
    }
    static Census c;
    for(auto p:a){
        need(p[0]>=35&&p[0]<=38);
        c.good[p[0]].push_back({p[1],p[2],p[3],p[4]});
    }
    for(int i=83;i<=limit;i++){
        c.classes.clear();c.n=c.v=c.w=0;c.run(i);
    }
}
