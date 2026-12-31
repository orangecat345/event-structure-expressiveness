// Independent nested loops for the last implications of the proof.
// We index arrows by rows in the reverse order of graph.py, use actual
// adjacency arrays, and check all pairs of deleted vertices.
#include <algorithm>
#include <array>
#include <cstdio>
#include <map>
using namespace std;
int A[5][5],score[64];
void form(int m,int r){
    for(int i=0;i<r;i++)for(int j=0;j<r;j++)if(i!=j){
        A[i][j]=m&1;m>>=1;
    }
}
int degree(int i,int n,int except=-1){
    int v=0;
    for(int j=0;j<n;j++)if(j!=except)v+=A[i][j];
    return v;
}
int extract(int n,int i,int j=-1){
    int g=0;
    for(int u=0;u<n;u++)if(u!=i&&u!=j)
        for(int v=0;v<n;v++)if(v!=u&&v!=i&&v!=j)
            g=g*2+A[u][v];
    return g;
}
int main(){
    for(int& v:score)if(scanf("%d",&v)!=1)return 3;
    map<pair<int,int>,int> freq;
    for(int m=0;m<4096;m++){
        form(m,4);
        int C=0,T=0;
        for(int i=0;i<4;i++){
            T=max(T,score[extract(4,i)]);
            int d=degree(i,4);
            int left=d==3?27:d==2?29:30;
            for(int j=0;j<4;j++)if(j!=i){
                int r=extract(4,i,j);
                int q=degree(j,4,i);
                C=max(C,left+(r==0||r==3?30:29)+(q==0?29:27));
            }
        }
        if(C<84||C+T+score[0]<243)return 1;
        ++freq[{C,T}];
    }
    for(auto& q:freq)printf("%d %d %d\n",q.first.first,q.first.second,q.second);
    int extra[64];
    for(int i=0;i<64;i++){
        extra[i]=81;
        for(int z=63-i;;z=(z-1)&(63-i)){
            extra[i]=min(extra[i],score[i|z]);
            if(!z)break;
        }
    }
    int ok=0;
    for(int m=0;m<(1<<20);m++){
        form(m,5);
        int val=0;
        for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=j){
            int d=degree(i,5);
            int lower=d==4?81:d==3?83:84;
            int g=extract(5,i,j);
            val=max(val,lower+score[g]+(degree(j,5,i)?81:extra[g]));
        }
        if(val>=243)++ok;
        else if(m!=0)return 1;
    }
    printf("%d\n",ok);
}
