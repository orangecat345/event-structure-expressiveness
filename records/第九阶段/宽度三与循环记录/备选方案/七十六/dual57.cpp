// Cross-check: move the FIRST core, not the second. Construct the
// permutations as rearrangements of bits, 16-bit rows and 64-bit planes.
// Certify a negative by pairwise disjoint *orders* or a dual mass bound. No set-cover solver.
#include <iostream>
#include <vector>
#include <cstdint>
#include <array>
#include <string>
#include <stdexcept>
using U=std::uint64_t;
using Grid=std::array<U,4>;
using Order=std::array<int,4>;
void test(bool b){if(!b)throw std::logic_error("bad packing audit");}
int weight(U x){return __builtin_popcountll(x);}
int matches(const Grid& a,const Grid& b){
    return weight(a[0]&b[0])+weight(a[1]&b[1])+weight(a[2]&b[2])+weight(a[3]&b[3]);
}
bool disjoint(const Grid& a,const Grid& b){
    return ((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3]))==0;
}
Grid plus(const Grid& a,const Grid& b){
    return {a[0]|b[0],a[1]|b[1],a[2]|b[2],a[3]|b[3]};
}
void mark(Grid& a,int pos){a[pos/64]|=U(1)<<(pos%64);}
std::vector<Order> group;
std::vector<Grid> orders;
void prepare(){
    // 24 bijections of four letters, stored by preimage.
    for(int a=3;a>=0;a--)for(int b=3;b>=0;b--)if(a!=b)
        for(int c=3;c>=0;c--)if(c!=a&&c!=b)group.push_back({a,b,c,6-a-b-c});
    test(group.size()==24);
    std::vector<int> pairs;
    for(int q=1;q<16;q++)if(weight(q)==2)pairs.push_back(q);
    for(int z=0;z<1296;z++){
        int k=(1091*z+281)%1296;
        Grid row={};
        for(int w=0;w<4;w++)if(pairs[k/216]>>w&1)
        for(int h=0;h<4;h++)if(pairs[k/36%6]>>h&1)
        for(int j=0;j<4;j++)if(pairs[k/6%6]>>j&1)
        for(int i=0;i<4;i++)if(pairs[k%6]>>i&1)mark(row,64*w+16*h+4*j+i);
        test(matches(row,row)==16);
        for(auto& x:orders)test(x!=row);
        orders.push_back(row);
    }
}
// Hull of leftover orders. For any non-negative order weights
// s(Q), one extra point accounts for at most the largest point load.
// If total > budget*max load, budget points cannot be enough.
// Each point and box occurs explicitly; all tests use integers.
bool certify(std::vector<Grid> const& boxes,int budget){
    std::vector<std::array<int,16>> rows;
    int num[256]={};
    for(const auto& v:boxes){
        int n=0;
        std::array<int,16> row;
        for(int i=0;i<4;i++)for(U t=v[i];t;t&=t-1){
            int j=64*i+__builtin_ctzll(t);
            ++num[j];
            row[n++]=j;
        }
        test(n==16);
        rows.push_back(row);
    }
    for(int method=0;method<4;method++){
        int cost[256]={},mass=0,peak=0;
        for(auto& row:rows){
            int denom=1;
            if(method)for(int j:row)if(denom<num[j])denom=num[j];
            int w=1000000;
            for(int q=0;q<method;q++)w/=denom;
            mass+=w;
            for(int j:row){cost[j]+=w;if(cost[j]>peak)peak=cost[j];}
        }
        // Budget is at most nine. Widen before multiplying.
        if(mass>1LL*budget*peak)return true;
    }
    return false;
}
bool details=false;
struct Check{
    U count[40]={};
    U visited=0,second=0,unresolved=0;
    void accept(Grid x,int k,int need,int i,int j,const Grid& m){
        ++visited;++count[k];
        Grid used={};int have=0;
        for(const Grid& r:orders)if(disjoint(x,r)&&disjoint(used,r)){
            if(++have==need)return;
            used=plus(used,r);
        }
        ++second;
        std::vector<Grid> list;
        for(const Grid& r:orders)if(disjoint(x,r))list.push_back(r);
        for(int p=2;p<12;p++){
            int u=0,n=int(list.size());Grid g={};
            for(int k=0;k<n;k++){
                const Grid& r=list[(k+(n*p/12))%n];
                if(disjoint(r,g)){
                    g=plus(g,r);
                    if(++u==need)return;
                }
            }
        }
        if(!certify(list,need-1)){
            ++unresolved;
            if(details){
                std::cout<<"E "<<i<<' '<<j<<' '<<need-1;
                for(auto v:m)std::cout<<' '<<std::hex<<v<<std::dec;
                std::cout<<'\n';
            }
        }
    }
};
struct Library{
    std::vector<Grid> input;
    std::vector<int> n,st;
    void read(){
        std::string s;int orbit;
        while(std::cin>>s>>orbit){
            test(s.size()==64&&orbit>0&&7962624%orbit==0);
            Grid a={};
            for(int p=0;p<64;p++){
                char c=s[63-p];int v=(c>='a'?c-'a'+10:c-'0');test(v>=0&&v<16);
                a[p/16]|=U(v)<<((p%16)*4);
            }
            n.push_back(matches(a,a));
            st.push_back(7962624/orbit);
            input.push_back(a);
        }
        test(std::cin.eof());
    }
    void process(int s,int i){
        std::vector<Check> r(input.size());
        const Grid source=input[i];
        int cnt=0,fix=0;
        for(auto& o:group){
            Grid g={};
            for(int x=0;x<256;x++)if((source[x/64]>>(x%64))&1){
                int index=0;
                for(int d=0;d<4;d++)index+=((x>>(d*2))&3)<<(2*o[d]);
                mark(g,index);
            }
            for(auto& a:group)for(auto& b:group){
                Grid xy={};
                for(int q=0;q<4;q++)for(int y=0;y<4;y++)for(int x=0;x<4;x++)
                    xy[q]|=((g[q]>>(4*b[y]+a[x]))&U(0x0001000100010001))<<(4*y+x);
                for(auto& c:group){
                    Grid z={};
                    for(int q=0;q<4;q++)for(int p=0;p<4;p++)
                        z[q]|=((xy[q]>>(16*c[p]))&U(65535))<<(16*p);
                    for(auto& d:group){
                        Grid m={z[d[0]],z[d[1]],z[d[2]],z[d[3]]};
                        ++cnt;if(m==source)++fix;
                        for(int j=i;j<int(input.size());j++){
                            auto& t=input[j];int k=matches(m,t);
                            int u=n[i]+n[j]-s;
                            if(k>=u&&k<=s-35)
                                r[j].accept({m[0]^t[0],m[1]^t[1],m[2]^t[2],m[3]^t[3]},k,1+k-u,i,j,m);
                        }
                    }
                }
            }
        }
        test(cnt==7962624&&fix==st[i]);
        for(int j=i;j<int(input.size());j++){
            // Each inverse permutation is counted once. Divide by the
            // stabilizer of j to use the FIRST audit's normalization.
            const auto& y=r[j];int d=st[j];
            test(y.visited%d==0);
            // The greedy ordering of the boxes can depend on the orientation.
            // Its fallback count is kept raw for this reason.
            std::cout<<s<<' '<<i<<' '<<j<<' '<<y.visited/d<<' '<<y.second<<' '<<y.unresolved;
            for(int k=n[i]+n[j]-s;k<=s-35;k++){
                test(y.count[k]%d==0);
                std::cout<<' '<<y.count[k]/d;
            }
            std::cout<<'\n';
        }
        std::cout.flush();
    }
};
int main(int argc,char** argv){
    test(argc==4||argc==5);
    details=argc==5;
    int s=std::stoi(argv[1]),l=std::stoi(argv[2]),h=std::stoi(argv[3]);
    prepare();Library f;f.read();
    test(s>=53&&s<=57&&l>=0&&h<=int(f.input.size())&&l<h);
    for(int i=l;i<h;i++)f.process(s,i);
}
