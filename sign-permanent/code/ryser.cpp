// Independent full-matrix verifier for the paired certificates. Uses
// shifted subset inclusion-exclusion. Unsigned arithmetic mod 2^192.
// n <= 42 gives 2*n! < 2^192, so the final signed recovery is unique.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <thread>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;
using U=uint64_t;
using W=__uint128_t;
struct Sum {
    U x=0,y=0,z=0;
    void add(U a,U b,U c) {
        W l=W(x)+a,m=W(y)+b+(l>>64);
        x=U(l); y=U(m); z+=c+U(m>>64);
    }
    void term(I a,I b,I c,U times,bool neg) {
        if(!a || !b || !c)return;
        neg^=(a<0)^(b<0)^(c<0);
        W ab=W(a<0?-a:a)*U(b<0?-b:b);
        U mag=c<0?-c:c;
        W low=W(U(ab))*mag;
        W high=(ab>>64)*mag+(low>>64);
        W scale=U(low)*W(times);
        W other=U(high)*W(times)+(scale>>64);
        U tail=U(high>>64)*times+U(other>>64);
        if(!neg) add(U(scale),U(other),tail);
        else { add(~U(scale),~U(other),~tail); add(1,0,0); }
    }
};
using Row=array<int8_t,42>;
struct MatrixData {
    Row offset{};
    vector<Row> pairs,single;
    int n;
};
void loop(const MatrixData& m,U start,U stop,Sum& result) {
    for(U code=start;code<stop;code++){
        Row v=m.offset;
        U u=code,t=1;
        bool neg=m.n%2;
        for(const Row& row:m.pairs){
            int d=u%3;u/=3;
            if(d==1){neg=!neg;t*=2;}
            for(int j=0;j<42;j++)v[j]+=d*row[j];
        }
        for(U k=0;k<(U(1)<<m.single.size());k++){
            if(k){
                int l=__builtin_ctzll(k);
                int f=(k>>(l+1))&1?-1:1;
                for(int j=0;j<42;j++)v[j]+=f*m.single[l][j];
                neg=!neg;
            }
            // |v_j| <= ceil(n/2) <= 21. Each group product fits int64_t.
            I a=1,b=1,c=1;
            for(int i=0;i<14;i++){a*=v[i];b*=v[i+14];c*=v[i+28];}
            result.term(a,b,c,t,neg);
        }
    }
}
int main(int argc,char**argv) {
    for(int file=1;file<argc;file++){
        ifstream in(argv[file]);
        int n; U target;
        if(!(in>>n>>target) || n<1||n>42 ||
           target!=(U(1)<<(n-(31-__builtin_clz(n+1)))))return 2;
        vector<Row> rows(n,Row{});
        MatrixData m;
        m.n=n;
        for(auto& r:rows)for(int j=0;j<n;j++){
            int z;
            if(!(in>>z)||(z!=1&&z!=-1))return 2;
            r[j]=z;
        }
        string extra;
        if(in>>extra)return 2;
        // For column j use shift = (#negative entries) - floor(n/2).
        m.offset.fill(1);
        for(int j=0;j<n;j++){
            int s=0;
            for(auto& r:rows)s+=(r[j]<0);
            m.offset[j]=s-n/2;
        }
        U states=1;
        while(!rows.empty()){
            Row r=rows.back();rows.pop_back();
            bool found=false;
            for(auto i=rows.begin();i!=rows.end();++i)if(*i==r){
                rows.erase(i); m.pairs.push_back(r); found=true; states*=3; break;
            }
            if(!found)m.single.push_back(r);
        }
        vector<thread> pool;
        const int nt=5;
        Sum ans[nt]{},total;
        for(int i=0;i<nt;i++)pool.emplace_back(loop,cref(m),states*i/nt,states*(i+1)/nt,ref(ans[i]));
        for(int i=0;i<nt;i++){
            pool[i].join();
            total.add(ans[i].x,ans[i].y,ans[i].z);
        }
        bool ok=total.x==target && !total.y && !total.z;
        cout<<(ok?"PASS ":"FAIL ")<<argv[file]<<" n="<<n<<" pairs="<<m.pairs.size()
            <<" states="<<(states<<m.single.size())<<" limbs="<<total.z<<","<<total.y<<","<<total.x<<endl;
        if(!ok)return 1;
    }
}
