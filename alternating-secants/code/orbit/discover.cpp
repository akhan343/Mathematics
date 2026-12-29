// Independent from orbit_verify.cpp. Apply a new vector by external
// multiplication to a previously expanded prefix. Cache common factors.
#define TR31_LIBRARY
#include "../discover.cpp"
#include <iostream>
#include <map>
#include <tuple>
#include <string>
#include <unordered_map>
using namespace std;
struct Action {
    int p,n;
    Table rows; // by degree
    vector<vector<tuple<int,int,int>>> edges;
    Action(int p_,int n_): p(p_),n(n_),rows(p+1),edges(p+1){
        if (p<1||p>10||n<p||n>26)throw runtime_error("shape");
        rows[0].push_back(0);
        for(int k=1;k<=p;k++){
            unordered_map<int,int> order;
            for(int j=0;j<(int)rows[k-1].size();j++)order[rows[k-1][j]]=j;
            for(int i=0;i<n;i++)for(int x:rows[k-1]){
                if (x>=1<<i)break;
                rows[k].push_back((1<<i)|x);
            }
            for(int x : rows[k]){
                int sign=(k%2?1:-1);
                for(int t=x;t;t=t&(t-1),sign=-sign){
                    int i=__builtin_ctz(t);
                    edges[k].emplace_back(order.at(x^(1<<i)),i,sign);
                }
            }
        }
    }
    void fill(const Vec& x,const Vec& g,vector<float>& a,int m,int& pos)const{
        unordered_map<int,Vec> cache;
        cache[0]=Vec{1};
        for(int y:x){
            int z=0,k=0;
            for(int rest=y;rest;rest&=rest-1){
                int b=rest&-rest;
                ++k;
                if(!cache.count(z|b)){
                    const Vec&v=cache.at(z);
                    Vec w(rows[k].size());
                    int col=__builtin_ctz(b);
                    const auto&es=edges[k];
                    int f=0;
                    for(int& val:w){
                        int s=0;
                        for(int j=0;j<k;j++){
                            auto [r,i,sign]=es[f++];
                            s+=sign*v[r]*g[i*n+col];
                        }
                        val=mod(s);
                    }
                    cache[z|b]=std::move(w);
                }
                z|=b;
            }
            int row=0;
            for(int v:cache.at(y))a[(row++)*m+pos]=v;
            pos++;
        }
    }
};
bool invertible(Vec a,int n){
    for(int i=0;i<n;i++){
        int j=i;
        while(j<n&&!a[j*n+i])j++;
        if(j==n)return false;
        if(i!=j)for(int l=i;l<n;l++)swap(a[i*n+l],a[j*n+l]);
        int iv=inv(a[i*n+i]);
        for(int h=i+1;h<n;h++){
            int v=a[h*n+i]*iv%P;
            for(int l=i+1;l<n;l++)a[h*n+l]=mod(a[h*n+l]-v*a[i*n+l]);
        }
    }
    return true;
}
int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int p,n,r;
    map<pair<int,int>,Action> actions;
    while(cin>>p>>n>>r){
        Table groups(r);
        int m=0;
        for(auto& v:groups){
            int c;cin>>c;
            v.resize(c);
            for(int& x:v)cin>>x;
            m+=c;
        }
        const auto&act=actions.try_emplace({p,n},p,n).first->second;
        int rows=act.rows[p].size();
        if(m>rows||m<1||rows>10000)throw runtime_error("invalid order");
        Vec ids(m);iota(ids.begin(),ids.end(),0);
        bool found=false;
        int best=0;
        for(int trial=0;trial<40&&!found;trial++){
            Stream rng{uint64_t(42+trial)};
            Table gl(r,Vec(n*n));
            bool valid=true;
            for(auto& g:gl){
                for(int&v:g)v=rng.next();
                if(!invertible(g,n)){valid=false;break;}
            }
            if(!valid)continue;
            vector<float> a(m*rows);
            int pos=0;
            for(int i=0;i<r;i++)act.fill(groups[i],gl[i],a,m,pos);
            Minor res=selectMinor(a,rows,m,ids);
            best=max(best,int(res.rows.size()));
            if(int(res.rows.size())==m){
                cout<<42+trial<<" "<<res.det;
                for(int t:res.rows)cout<<" "<<t;
                cout<<endl;
                found=true;
            }else if(trial>=3&&best>0)break;
        }
        if(!found)cout<<0<<" "<<best<<endl;
    }
}
