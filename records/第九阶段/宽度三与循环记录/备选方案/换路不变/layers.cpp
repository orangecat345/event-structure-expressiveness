// S4-invariant five-road covers. A slice is a union of S4 word classes
// for the first four positions. Its bad set records all missed S4
// demand classes. Four slices suffice iff every two bad sets are disjoint.
#include <cstdint>
#include <array>
#include <vector>
#include <algorithm>
#include <cstdio>
#include <stdexcept>
using namespace std;
using U=uint64_t;
struct Pair { U lo,hi; };
struct Item {U mask;Pair bad;};
const int countTypes=35, countDemand=126;
const int low4=35;
int price[countTypes];
Pair hit[countTypes];
vector<Item> sets[40],roots[40];
int cap,top;
int relabel[24][countTypes];
void must(bool b){if(!b)throw runtime_error("symmetric slice input");}
bool dis(const Item&x,const Item& y){return !( (x.bad.lo&y.bad.lo)|(x.bad.hi&y.bad.hi));}
U permute(U mask,int t){
    U r=0;
    while(mask){int i=__builtin_ctzll(mask);mask&=mask-1;r|=U(1)<<relabel[t][i];}
    return r;
}
bool representative(U m){for(int t=0;t<24;t++)if(permute(m,t)<m)return false;return true;}
void generate(int start,int cost,U m,Pair bad){
    if(!(bad.lo|bad.hi)){
        must(cost>=low4);
        return;
    }
    sets[cost].push_back({m,bad});
    if(4*cost<=cap&&representative(m))roots[cost].push_back({m,bad});
    for(int j=start;j<countTypes;j++)if(cost+price[j]<=top)
        generate(j+1,cost+price[j],m|(U(1)<<j),{bad.lo&~hit[j].lo,bad.hi&~hit[j].hi});
}
int main(int argc,char **argv){
    must(argc==2);
    cap=atoi(argv[1]);must(cap>=71&&cap<=86);
    // The first three slices together cost >=53.
    top=cap-53;
    for(int i=0;i<countTypes;i++){
        unsigned long long lo,hi;
        must(scanf("%d %llx %llx",price+i,&lo,&hi)==3&&price[i]>0);
        hit[i]={lo,hi};
    }
    for(int t=0;t<24;t++){
        U seen=0;
        for(int i=0;i<countTypes;i++){
            int j;must(scanf("%d",&j)==1&&j>=0&&j<countTypes&&price[i]==price[j]);
            seen|=U(1)<<j;relabel[t][i]=j;
        }
        must(seen==(U(1)<<countTypes)-1);
    }
    generate(0,0,0,{~U(0),(U(1)<<(countDemand-64))-1});
    unsigned long long solutions=0;
    for(int a=0;4*a<=cap;a++){
        const int minB=max(a,low4-a),maxD=cap-a-2*minB;
        if(minB>maxD)continue;
        unsigned long long nb=0,nc=0,nd=0,wins=0;
        for(auto&A:roots[a]){
            vector<Item> good[40];
            for(int b=minB;b<=maxD;b++){
                for(auto&B:sets[b])if(dis(A,B))good[b].push_back(B);
            }
            for(int b=minB;b*3+a<=cap;b++)for(auto&B:good[b]){
                nb++;
                for(int c=b;c*2+b+a<=cap;c++)for(auto&C:good[c]){
                    if(!dis(B,C))continue;
                    nc++;
                    for(int d=c;d+c+b+a<=cap;d++)for(auto&D:good[d]){
                        nd++;
                        if(!dis(B,D)||!dis(C,D))continue;
                        wins++;solutions++;
                        if(solutions<=100000)printf("W %d %d %d %d %llx %llx %llx %llx\n",a,b,c,d,
                         (unsigned long long)A.mask,(unsigned long long)B.mask,(unsigned long long)C.mask,(unsigned long long)D.mask);
                    }
                }
            }
        }
        printf("S %d %llu %llu %llu %llu %llu %llu\n",a,(unsigned long long)sets[a].size(),
              (unsigned long long)roots[a].size(),nb,nc,nd,wins);
        fflush(stdout);
    }
    printf("T %llu\n",solutions);
}
