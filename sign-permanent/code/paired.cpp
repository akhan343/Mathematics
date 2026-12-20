#include <array>
// Append a final equal pair. The mixed quadratic form is evaluated by
// tabulating both halves and all single-flip differences.
#define SEARCH_UTILS_ONLY
#include "search.cpp"
using RowI=array<I,D>;
struct Energy {I value; array<I,15> gradient;};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    Input h{};
    int n=h.n=stoi(argv[1]),m=h.m=n-2;
    if(n<4||n>30||n%2)return 2;
    RNG gen{stoull(argv[2])};
    h.t=m/2-1;h.s=2;
    U N=1;
    for(int i=0;i<h.t;i++)N*=3;
    cerr<<"order "<<n<<" states "<<2*N<<" seed "<<argv[2]<<endl;
    for(int k=1;k<=stoi(argv[3]);k++){
        for(int i=0;i<m;i+=2)for(int j=0;j<n;j++)
            h.a[i][j]=h.a[i+1][j]=gen.sign();
        const int nt=n<18?1:5;
        Sums out[5]{};
        vector<thread> pool;
        for(int i=0;i<nt;i++)pool.emplace_back(partial,cref(h),ref(out[i]),N*i/nt,N*(i+1)/nt);
        for(auto &job:pool)job.join();
        pool.clear();
        I C[D][D]{},target=I(1)<<(exponent(n)-exponent(n-2)-1);
        Z bound=target,scale=Z(1)<<(exponent(n-2)-1);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            W p=0;
            for(int l=0;l<nt;l++)p+=out[l].a[i][j]+out[l].a[j][i];
            Z a=(p>>127)?-Z(-p):Z(p);
            if(a%scale)throw runtime_error("not divisible");
            a/=scale;
            bound+=4*(a<0?-a:a);
            if(bound>INT64_MAX)throw runtime_error("range");
            C[i][j]=C[j][i]=a;
        }
        // Separate the bits that change fastest in a binary reflected Gray code.
        int b=n/2, L=1<<b, H=1<<(n-b-1);
        vector<I> low(L);
        vector<Energy> high(H);
        for(int u=0;u<L;u++){
            int mask=u^(u>>1);
            if(u){
                int i=__builtin_ctz(u);
                I change=0;
                for(int j=0;j<b;j++)change+= ((mask>>j)&1)?-C[i][j]:C[i][j];
                low[u]=low[u-1]+(((mask>>i)&1)?-2:2)*change;
            }else{
                for(int i=0;i<b;i++)for(int j=i+1;j<b;j++)low[0]+=C[i][j];
            }
        }
        for(int v=0;v<H;v++){
            for(int j=b;j<n;j++){
                I e=(v>>(j-b))&1?-1:1;
                for(int i=0;i<b;i++)high[v].gradient[i]+=e*C[i][j];
                for(int i=b;i<j;i++)high[v].value+=((v>>(i-b))&1?-e:e)*C[i][j];
            }
        }
        int found[5]={-1,-1,-1,-1,-1};
        for(int w=0;w<nt;w++)pool.emplace_back([&,w]{
            for(int v=H*w/nt;v<H*(w+1)/nt;v++){
                const auto& F=high[v];
                I sum=F.value+accumulate(F.gradient.begin(),F.gradient.end(),I(0));
                for(int u=0;u<L;u++){
                    if(u){
                        int i=__builtin_ctz(u);
                        sum+=((u>>(i+1))&1?2:-2)*F.gradient[i];
                    }
                    I y=sum+low[u];
                    if(y==target||y==-target){
                        found[w]=(v<<b) | (u^(u>>1)) | (y<0?1<<n:0);
                        return;
                    }
                }
            }
        });
        for(auto& job:pool)job.join();
        if(k%5==0)cerr<<"trial "<<k<<endl;
        for(int flag:found)if(flag>=0){
            ofstream f(argv[4]);
            f<<n<<" "<<(I(1)<<exponent(n))<<"\n";
            for(int j=0;j<n;j++)h.a[m][j]=h.a[m+1][j]=(flag>>j)&1?-1:1;
            if((flag>>n)&1)for(int i=0;i<n;i++)h.a[i][0]*=-1;
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)f<<h.a[i][j]<<(j+1==n?'\n':' ');
            cerr<<"candidate at trial "<<k<<endl;
            return f.good()?0:2;
        }
    }
    return 1;
}
