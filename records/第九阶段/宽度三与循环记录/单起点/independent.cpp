// Second triple checker.  Faces in increasing endpoint order, explicit
// candidate values of the three outside ranks, no fixed point iteration.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct Face{int rank,size,m[2],r[2];};
struct Cut{
    int p,k,l[2],out[2],side[2],in[2],minM,z;
    bool valid(int w,int budget){
        if(k+p+9>budget)return false;
        minM=p;
        if(((in[0]&7)==7||(in[1]&7)==7)&&w<3*p)return false;
        for(int i:{0,1})if(out[i])minM=max(minM,required(side[i]));
        if(out[0]&&out[1]){
            if((out[0]&out[1]&7)||((out[0]&7)==7)||((out[1]&7)==7))
                minM=max(minM,9);
        }
        z=w-minM-p;
        return w>=2*minM;
    }
    int required(int bits)const{
        constexpr int weights[8]={6,7,8,8,8,8,9,9};
        return (bits&7)?weights[bits&7]:bits?7:6;
    }
    // Attach the two strong/weak statuses explicitly, independently
    // of the other slices.  Status 0 = both weak, 3 = both strong.
    int table(int which,int bound,int s0,int s1)const{
        int ans=100;
        for(int status=0;status<4;status++){
            int cap[2]={s0,s1};
            bool ok=true;
            for(int a:{0,1}){
                int t=(status>>a)&1;
                if(which==0){ // d
                    if(t!=!!(out[a]&8))ok=false;
                    cap[a]-=l[a];
                }else if(which==1){ // cab
                    if(!(out[a]&16)&&t!=!!(out[a]&4))ok=false;
                }else if(!out[a]&&t)ok=false; // ca
                if(cap[a]<0)ok=false;
            }
            if(!ok)continue;
            int v=9;
            if(status==0){
                if(bound<=5&&(side[0]||side[1]))continue;
                v=12;
                int t=max(cap[0],cap[1]);
                if(bound<=9&&t==0)v=max(v,15);
                if(bound<=9&&t<=1)v=max(v,14);
                if(bound<=8)v=max(v,t? (t==1?16:14):18);
                if(bound<=7)v=max(v,t? (t==1?18:17):21);
                if(bound<=5)v=max(v,25);
            }else if(status==3){
                if(bound<9)continue;
                if(cap[0]<3||cap[1]<3)v++;
            }else{
                int j=status-1;
                if(bound<required(side[j]))continue;
                v=11;
                if(bound<=8)v+=2;
                if(bound<=7)v+=2;
                if(bound<=8&&cap[j]<=1)v=max(v,17);
            }
            ans=min(ans,v);
        }
        return ans;
    }
    // Once q is chosen the largest permitted t is at least as favorable
    // as any smaller t. Test the budget inequalities without ceiling division.
    bool allowed(int w,int budget,int s,int sj,int sk,int hot)const{
        if(s<2*hot||s>z)return false;
        for(int q=p;q<=(w-s)/2;q++){
            int t=min(w/2,w-s-q);
            if(t<minM)continue;
            int da=table(0,q,sj,sk);
            if(da+p+k>budget)continue;
            int fa=table(1,t,sj,sk),ta=table(2,t,sj,sk);
            int u=budget-max(max(k,da),max(ta,fa))-da;
            if(u<p||2*u<fa||u+s<2*p||2*u+s<p+fa)continue;
            if(u<3*hot||u+2*s<9*hot||(!s&&u<ta))continue;
            return true;
        }
        return false;
    }
};
struct Attempt{
    int total,price;
    const Face* edge[3]; // 01,02,12
    int arrow[3][3]{},hot[3]{};
    int other[3][2]={{1,2},{0,2},{0,1}};
    Cut c[3]{};
    bool check(const int*tgt){
        int m=0;
        for(int d=0;d<3;d++){
            int i=2-d,j=other[i][0],k=other[i][1];
            const auto& x=*edge[d];
            arrow[j][k]=x.m[0];arrow[k][j]=x.m[1];
            hot[j]=max(hot[j],x.r[0]);hot[k]=max(hot[k],x.r[1]);
            auto& v=c[i];v.p=x.rank;v.k=x.size;
            for(int a:{0,1}){v.l[a]=x.r[a];v.side[a]=x.m[a];}
        }
        for(int i=2;i>=0;i--)for(int j=2;j>=0;j--)if(i!=j)
            m=(m>>1)|((arrow[i][j]&8)<<2);
        price=tgt[m]-2*total-1;
        for(int i=0;i<3;i++){
            for(int a:{0,1}){
                int j=other[i][a];
                c[i].out[a]=arrow[i][j];c[i].in[a]=arrow[j][i];
            }
            if(!c[i].valid(total,price) || c[i].z<2*hot[i])return false;
        }
        // Filter individual rank sets once using the most generous
        // neighbor caps. Finally test the exact Cartesian product.
        int S[3][32]{},N[3]{};
        for(int i=0;i<3;i++){
            int j=other[i][0],k=other[i][1];
            for(int s=c[i].z;s>=2*hot[i];s--){
                if(!c[i].allowed(total,price,s,c[j].z,c[k].z,hot[i]))continue;
                S[i][N[i]++]=s;
            }
            if(!N[i])return false;
        }
        for(int i=0;i<N[0];i++)for(int j=0;j<N[1];j++)for(int k=0;k<N[2];k++){
            int x=S[0][i],y=S[1][j],z=S[2][k];
            if(c[0].allowed(total,price,x,y,z,hot[0]) &&
               c[1].allowed(total,price,y,x,z,hot[1]) &&
               c[2].allowed(total,price,z,x,y,hot[2]))return true;
        }
        return false;
    }
};
int main(){
    int n;if(!(cin>>n)||n<=0)return 3;
    vector<Face> F(n);
    for(auto& f:F)if(!(cin>>f.rank>>f.size>>f.m[0]>>f.m[1]>>f.r[0]>>f.r[1]))return 3;
    int L[64];
    for(int& x:L)if(!(cin>>x)||x<27||x>81)return 3;
    for(int t=12;t<=24;t++){
        vector<int> A;
        for(int i=n-1;i>=0;i--)if(F[i].size+F[i].rank+2*t+9<=80&&F[i].rank<=t/2)A.push_back(i);
        uint64_t how=0;
        for(int x:A)for(int y:A)for(int z:A){
            Attempt m{t,0,{&F[x],&F[y],&F[z]}};
            if(m.check(L)){cout<<"COUNTER "<<t<<" "<<x<<" "<<y<<" "<<z<<endl;return 1;}
            ++how;
        }
        cout<<t<<" "<<A.size()<<" "<<how<<endl;
    }
}
