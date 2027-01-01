// Symmetric polynomial search for order five. The columns are orbit sums
// of products, the rows are entry monomials modulo transpose and S5.
#include <array>
#include <unordered_map>
#include <vector>
#include <algorithm>
#include <iostream>
#include <cstdio>
#include <cassert>
#include <chrono>
using namespace std;
using U=__uint128_t;
struct hash128{size_t operator()(U a) const{
    auto b=uint64_t(a)*0x9e3779b97f4a7c15ULL + uint64_t(a>>64)*0x4f1bbcdc67634f59ULL;
    b^=b>>30;b*=0xbf58476d1ce4e5b9ULL;b^=b>>27;return b;
}};
using P=unordered_map<U,long long,hash128>;
P one={{0,1}};
void add(P&c,const P&a,long long u=1){for(auto [m,k]:a)c[m]+=k*u;}
void clean(P&c){for(auto i=c.begin();i!=c.end();)if(!i->second)i=c.erase(i);else ++i;}
P operator*(const P&a,const P&b){
    P c;
    for(auto [m,i]:a)for(auto [n,j]:b)c[m+n]+=i*j; clean(c); return c;
}
P diff(P a,const P&b){add(a,b,-1);clean(a);return a;}
P mat[2][5][5];
P det(int v,int rows,int cols){
    if(!rows)return one;
    int i=__builtin_ctz(rows); long long s=1;
    P out;
    for(int j=cols;j;j&=j-1){
        int h=__builtin_ctz(j);
        add(out,mat[v][i][h]*det(v,rows^(1<<i),cols^(1<<h)),s);
        s*=-1;
    }
    clean(out);return out;
}
struct Gen{int d,id;P p;};
vector<Gen> gs;
int mapid[120][512],rankid[512],vmap[240][25],np;
using Perm=array<int,5>;
unordered_map<U,int,hash128> ids;
vector<int> terms;
int perms[120][5];
U canonical(U m){
    int sum[5]={},n=0;unsigned char val[15];
    for(int i=0;m;i++,m>>=4)for(int j=m&15;j;j--){
        sum[i/5]++;val[n++]=i;
    }
    U ans=~U(0);
    for(int p=0;p<120;p++){
        bool ok=true;int prev=16;
        for(int i=0;i<5;i++){
            int k=sum[perms[p][i]];
            if(k>prev){ok=false;break;}
            prev=k;
        }
        if(!ok)continue;
        U a=0,b=0;
        for(int j=0;j<n;j++){
            a+=U(1)<<vmap[2*p][val[j]];b+=U(1)<<vmap[2*p+1][val[j]];
        }
        ans=min({ans,a,b});
    }
    assert(ans!=~U(0));return ans;
}
size_t cols=0,nz=0;
void save(){
    for(int p=1;p<120;p++){
        int tmp[16],i=0;
        for(int x:terms)tmp[i++]=rankid[mapid[p][gs[x].id]];
        sort(tmp,tmp+i);
        if(lexicographical_compare(tmp,tmp+i,terms.begin(),terms.end()))return;
    }
    P poly=one;
    for(int i:terms)poly=poly*gs[i].p;
    unordered_map<int,long long> h;
    for(auto [m,q]:poly){
        U k=canonical(m);
        int id=ids.emplace(k,ids.size()).first->second;
        h[id]+=q;
    }
    for(int i:terms)printf("%d,",gs[i].id);
    for(auto [id,q]:h)if(q){printf(" %d:%lld",id,q);nz++;}
    puts("");
    if(++cols%2000==0)cerr<<ids.size()<<' '<<cols<<' '<<nz<<'\n';
}
void go(int n,int start){
    if(!n)return save();
    for(int i=start;i<int(gs.size())&&gs[i].d<=n;i++){
        terms.push_back(i);go(n-gs[i].d,i);terms.pop_back();
    }
}
int main(int argc,char** argv){
    int deg=atoi(argv[1]);
    if(deg<5||deg>14)return 1;
    auto start=chrono::steady_clock::now();
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)
        mat[0][i][j][U(1)<<(4*(i*5+j))]=1;
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(int k=0;k<5;k++)
        add(mat[1][i][j],mat[0][i][k]*mat[0][k][j]);
    P e[6];
    for(int v=0;v<2;v++)for(int mask=1;mask<32;mask++){
        if(v && mask==31)continue;
        auto p=det(v,mask,mask);
        int d=__builtin_popcount(mask);
        if(!v)add(e[d],p);
        gs.push_back({d*(v+1),v*32+mask,p});
    }
    gs.push_back({5,64,diff(e[1]*e[4],e[2]*e[3])});
    if(argc>=3)gs.push_back({4,65,diff(e[1]*e[3],e[2]*e[2])});
    if(argc>=4){
        for(int i=0;i<5;i++){
            P m[5],s[6];
            for(int j=1;j<32;j++){
                int d=__builtin_popcount(j);
                if((j>>i)&1)add(s[d],det(0,j,j));
                else add(m[d],det(0,j,j));
            }
            P h=diff(m[3]*m[3],m[1]*m[2]*m[3]);
            add(h,m[1]*m[1]*m[4]);
            gs.push_back({6,66+i,h});
            P k=diff(s[1]*s[4]*s[4],s[2]*s[3]*s[4]);
            add(k,s[2]*s[2]*s[5]);
            gs.push_back({9,71+i,k});
        }
        P g=diff(one,one);add(g,e[3]*e[3],5);add(g,e[1]*e[1]*e[4],4);
        add(g,e[1]*e[2]*e[3],-6);
        gs.push_back({6,76,g});
    }
    vector<U> cycles;
    if(argc>=5){
        for(int j=1;j<32;j++){
            int d=__builtin_popcount(j);
            if(d<2)continue;
            for(auto [m,c]:det(0,j,j)){
                int k=__builtin_ctz(j),z=k,h=0;
                do{
                    for(int i=0;i<5;i++)if((m>>(4*(5*z+i)))&1){z=i;break;}
                    h++;
                }while(z!=k);
                if(h!=d)continue;
                gs.push_back({2*d,80+int(cycles.size()),P{{m+m,1}}});
                cycles.push_back(m);
            }
        }
    }
    sort(gs.begin(),gs.end(),[](auto&a,auto&b){return a.d==b.d?a.id<b.id:a.d<b.d;});
    for(int i=0;i<gs.size();i++)rankid[gs[i].id]=i;
    Perm a={0,1,2,3,4};
    do{
        for(int i=0;i<5;i++){
            perms[np][a[i]]=i;
            for(int j=0;j<5;j++){
                vmap[2*np][5*i+j]=4*(a[i]*5+a[j]);
                vmap[2*np+1][5*i+j]=4*(a[j]*5+a[i]);
            }
        }
        for(auto& g:gs){
            int m=g.id&31,b=g.id-m;
            for(int j=0;j<5;j++)if(m>>j&1)b+=1<<a[j];
            int r=g.id;
            if(r<64)r=b;
            else if(r>=66 && r<=70)r=66+a[r-66];
            else if(r>=71 && r<=75)r=71+a[r-71];
            else if(r>=80){
                U m=cycles[r-80],q=0;
                for(int i=0;i<25;i++)if((m>>(4*i))&1)q+=U(1)<<vmap[2*np][i];
                r=80+int(find(cycles.begin(),cycles.end(),q)-cycles.begin());
                assert(r<80+cycles.size());
            }
            mapid[np][g.id]=r;
        }
        np++;
    }while(next_permutation(a.begin(),a.end()));
    go(deg,0);
    cerr<<"final "<<deg<<" "<<ids.size()<<' '<<cols<<' '<<nz<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<'\n';
}
