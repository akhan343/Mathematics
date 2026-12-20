// Exact two-row completion with a partially paired core. C++17, unsigned
// __int128 for modular polarization. The core has even size m <= 40.
// Usage: search n pairs seed trials output. n must be m+2 or m+3.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <numeric>
#include <thread>
using namespace std;
using Z=__int128_t;
using W=__uint128_t;
using I=int64_t;
using U=uint64_t;
const int D=44;
struct Sums { W a[D][D]{}; };
struct Input {
    int n,m,t,s;
    int a[D][D]{};
};
struct RNG {
    U state;
    U next() {
        U x=(state+=0x9e3779b97f4a7c15ULL);
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        x=(x^(x>>27))*0x94d049bb133111ebULL;
        return x^(x>>31);
    }
    int sign(){return (next()>>63)?1:-1;}
};
int exponent(int n){return n-(31-__builtin_clz(n+1));}

// For omitted columns j,k form products of all other half sums. With
// three columns omitted, sum over the third omission (a fixed +1 row).
void collect(Sums& out, const int* v, int n, int extra, W w) {
    int r=0,zero[3],z=0,b[D];
    for(int j=0;j<n;j++) {
        if(v[j]) b[r++]=j;
        else { if(z==extra+2) return; zero[z++]=j; }
    }
    // Reduce to symmetric monomial sums. All operations here are modulo 2^128.
    W p[D+1],d[D+1];
    p[0]=w; d[0]=0;
    for(int i=0;i<r;i++){
        p[i+1]=p[i]*v[b[i]];
        if(extra) d[i+1]=d[i]*v[b[i]]+p[i];
    }
    if(z==extra+2){
        for(int i=0;i<z;i++)for(int j=i+1;j<z;j++)out.a[zero[i]][zero[j]]+=p[r];
        return;
    }
    if(extra && z==2)out.a[zero[0]][zero[1]]+=d[r];
    W suffix=1,ds=0;
    for(int i=r-1;i>=0;i--){
        int j=b[i];
        if(z){
            W c=(extra && z==1)?d[i]*suffix+p[i]*ds:p[i]*suffix;
            for(int a=0;a<z;a++)out.a[zero[a]][j]+=c;
        }
        if(z==0 || (z==1 && extra)){
            W p2=suffix,d2=ds;
            for(int l=i-1;l>=0;l--){
                out.a[b[l]][j]+= (extra && !z) ? d[l]*p2+p[l]*d2 : p[l]*p2;
                if(extra && !z) d2=d2*v[b[l]]+p2;
                p2*=v[b[l]];
            }
        }
        if(extra) ds=ds*v[j]+suffix;
        suffix*=v[j];
    }
}

void partial(const Input& h,Sums& out,U start,U stop) {
    const auto& a=h.a;
    for(U u=start;u<stop;u++){
        int v[D]{};
        U g=u;
        W w=1;
        for(int i=0;i<h.t;i++){
            int f=int(g%3)-1; g/=3;
            if(!f) {w*=-2;continue;}
            for(int j=0;j<h.n;j++)v[j]+=f*a[2*i][j];
        }
        for(int j=0;j<h.n;j++){
            int x=0;
            for(int i=2*h.t;i<h.m;i++)x+=a[i][j];
            v[j]+=x/2;
        }
        for(unsigned k=0;k<(1u<<(h.s-1));k++){
            if(k){
                int l=__builtin_ctz(k),c=(k>>(l+1))&1?1:-1;
                for(int j=0;j<h.n;j++)v[j]+=c*a[2*h.t+l][j];
            }
            collect(out,v,h.n,h.n-h.m-2,(k&1)?-w:w);
        }
    }
}
U mixed(U x){return (x^(x>>31))*0x9e3779b97f4a7c15ULL;}
struct Table {
    int b,len;
    vector<unsigned> heads,links;
    vector<I> values;
    Table(int n):b((n-1)/2),len(1<<b),heads(2*len),links(len),values(len){}
    unsigned loc(I x) const {return unsigned(mixed(U(x))>>(63-b));}
    bool find(int n,const I* c,I target,int* result){
        // Global row negation symmetry. Fix the last sign, allow both targets.
        fill(heads.begin(),heads.end(),0);
        I x=accumulate(c,c+b,I(0));
        for(int k=0;k<len;k++){
            if(k){ int i=__builtin_ctz(k); x+=((k>>(i+1))&1?2:-2)*c[i]; }
            unsigned pos=loc(x);
            links[k]=heads[pos]; values[k]=x; heads[pos]=k+1;
        }
        I y=accumulate(c+b,c+n,I(0));
        for(int k=0;k<(1<<(n-b-1));k++){
            if(k){ int i=__builtin_ctz(k); y+=((k>>(i+1))&1?2:-2)*c[b+i]; }
            for(int s:{1,-1}){
                I t=s*target-y;
                for(unsigned e=heads[loc(t)];e;e=links[e-1])if(values[e-1]==t){
                    U mask=U(e-1)^((e-1)>>1);
                    mask|=U(k^(k>>1))<<b;
                    for(int j=0;j<n;j++) result[j]=((mask>>j)&1)?-s:s;
                    return true;
                }
            }
        }
        return false;
    }
};

#ifndef SEARCH_UTILS_ONLY
int main(int argc,char** argv){
    if(argc!=6) return 2;
    Input h{};
    int n=h.n=stoi(argv[1]),m=h.m=(n-2)/2*2,t=h.t=stoi(argv[2]);
    h.s=m-2*t;
    if(n<5||m>40||t<0||h.s<0||h.s>28) return 2;
    // If all core rows are paired, enumerate the final pair as two
    // single rows so that the last sign can still be fixed globally.
    if(h.s==0){--h.t;h.s=2;}
    RNG gen{stoull(argv[3])};
    int trials=stoi(argv[4]);
    // Start with a random paired rectangular matrix. Avoid extra duplicate columns.
    for(int i=0;i<m;i++)for(int j=0;j<n;j++)
        h.a[i][j]=i<2*t && i%2?h.a[i-1][j]:gen.sign();
    if(n%2)fill(h.a[m],h.a[m]+n,1);
    U N=1;
    for(int i=0;i<h.t;i++)N*=3;
    cerr<<"order "<<n<<" paired rows "<<2*t<<" states "<<(N<<(h.s-1))<<" seed "<<argv[3]<<endl;
    const int threads=5;
    vector<Sums> out(threads);
    vector<thread> workers;
    for(int i=0;i<threads;i++)workers.emplace_back(partial,cref(h),ref(out[i]),N*i/threads,N*(i+1)/threads);
    for(auto& job:workers)job.join();
    // For m+3 columns the summed minors are (m+1)-order permanents /2.
    // Above order 34 the trivial bound is insufficient. The scale-2^128
    // lift is a search heuristic in that case; verify a hit independently.
    Z scale=Z(1)<<(exponent(n-2)-1);
    Z C[D][D]{};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        W u=0;
        for(auto& w:out)u+=w.a[i][j]+w.a[j][i];
        if(u==W(1)<<127)throw runtime_error("half range");
        Z a=u>>127?-Z(-u):Z(u);
        if(a%scale)throw runtime_error("not divisible");
        C[i][j]=C[j][i]=a/scale;
        if(C[i][j] >= (Z(1)<<100) || C[i][j]<=-(Z(1)<<100))throw runtime_error("large");
    }
    cerr<<"minors ready"<<endl;
    I target=I(1)<<(exponent(n)-exponent(n-2));
    Table tbl(n);
    I c[D]{};
    int calls=0;
    for(int trial=1;trial<=trials;trial++){
        int *x=h.a[n-2], *y=h.a[n-1];
        for(int j=0;j<n;j++)x[j]=gen.sign();
        Z bound=target;
        for(int i=0;i<n;i++){
            Z s=0;
            for(int j=0;j<n;j++)s+=C[i][j]*x[j];
            bound+=4*(s>0?s:-s);
            if(bound>INT64_MAX)throw runtime_error("use wider lookup");
            c[i]=I(s);
        }
        I g=accumulate(c,c+n,I(0),[](I a,I b){return gcd(a,b);});
        if(!g || target%g || (accumulate(c,c+n,I(0))-target)%(2*g))continue;
        if((calls++%500)==0) cerr<<"trial "<<trial<<" calls "<<calls<<" gcd "<<g<<" bound "<<I(bound)<<endl;
        if(tbl.find(n,c,target,y)){
            ofstream f(argv[5]);
            f<<n<<" "<<(I(1)<<exponent(n))<<"\n";
            for(int i=0;i<n;i++) for(int j=0;j<n;j++) f<<h.a[i][j]<<(j+1==n?'\n':' ');
            cerr<<"candidate at trial "<<trial<<" calls "<<calls<<endl;
            return f.good()?0:2;
        }
    }
    cerr<<"no hit in "<<trials<<" trials, calls "<<calls<<endl;
    return 1;
}
#endif
