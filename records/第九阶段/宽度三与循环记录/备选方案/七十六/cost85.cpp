// All 24^5 independent letter assignments per small-support class.
// The same four additive prices are used on each axis, so a permutation
// of axes preserves both objectives after permuting the assignments.
#include <algorithm>
#include <array>
#include <vector>
#include <cstdio>
#include <cstdlib>
using namespace std;
using perm=array<int,4>;
struct node {int peak=9999,n=0,arg=0;};
struct suffix {int total=0,c[10];};
int main(){
    vector<perm> f;
    perm d={0,1,2,3},a;
    for(int i=0;i<4;++i)if(scanf("%d",&a[i])!=1)return 1;
    do{f.push_back({a[d[0]],a[d[1]],a[d[2]],a[d[3]]});}
    while(next_permutation(d.begin(),d.end()));
    int m;
    if(scanf("%d",&m)!=1||m!=9)return 2;
    for(int h=0;h<m;++h){
        vector<array<int,3>> cell[10];
        for(int i=0;i<85;++i){
            char word[6];if(scanf("%5s",word)!=1)return 3;
            int row=word[3]-'0',col=word[4]-'0';
            int j=(row==3&&col==3)?9:3*row+col;
            if(j<0||j>=10)return 4;
            cell[j].push_back({word[0]-'0',word[1]-'0',word[2]-'0'});
        }
        vector<suffix> tail;
        for(auto x:f)for(auto y:f){
            suffix s;
            for(int j=0;j<10;++j){
                s.c[j]=x[j/3]+y[j<9?j%3:3];
                s.total+=s.c[j]*int(cell[j].size());
            }
            tail.push_back(s);
        }
        vector<node> by(50000);
        int step=0;
        for(auto x:f)for(auto y:f)for(auto z:f){
            int fees[10]={},sum=0;
            for(int j=0;j<10;++j){
                for(auto w:cell[j]){
                    int v=x[w[0]]+y[w[1]]+z[w[2]];
                    sum+=v; fees[j]=max(fees[j],v);
                }
            }
            for(const auto& q:tail){
                int price=sum+q.total,top=0;
                for(int i=0;i<10;++i)top=max(top,fees[i]+q.c[i]);
                auto& e=by[price];
                if(top<e.peak){e.peak=top;e.n=0;e.arg=step;}
                if(top==e.peak)e.n++;
                ++step;
            }
        }
        if(step!=7962624)return 5;
        int low=9999;
        for(int i=0;i<int(by.size());++i){
            const auto& e=by[i];if(e.peak>=low)continue;
            low=e.peak;
            printf("%d %d %d %d %d\n",h,i,e.peak,e.n,e.arg);
        }
    }
    return 0;
}
