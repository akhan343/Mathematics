// One-row search at odd orders where all earlier rows come in equal pairs.
// For y_i in {-1,0,1}, each 0 has signed weight -2. Signs are grouped
// in the full (unhalved) sum over 2^(n-1) row sign vectors.
#define SEARCH_UTILS_ONLY
#include "search.cpp"

struct Vect { W a[D]{}; };
void sum_vectors(const Input& h, U start,U stop,Vect& out){
    int n=h.n;
    for(U mask=start;mask<stop;mask++){
        int v[D]{};
        W w=1;
        U u=mask;
        for(int i=0;i<h.t;i++){
            int c=int(u%3)-1;u/=3;
            if(!c) w*=-2;
            else for(int j=0;j<n;j++) v[j]+=c*h.a[2*i][j];
        }
        // Skip when a second zero precludes every one-column omission.
        int z=-1;
        bool skip=false;
        for(int j=0;j<n;j++)if(!v[j]){
            if(z>=0){skip=true;break;}
            z=j;
        }
        if(skip) continue;
        if(z>=0){
            v[z]=1;
            for(int j=0;j<n;j++)w*=v[j];
            out.a[z]+=w;
        }else{
            W p[D+1]; p[0]=w;
            for(int j=0;j<n;j++)p[j+1]=p[j]*v[j];
            W suffix=1;
            for(int j=n-1;j>=0;j--){out.a[j]+=suffix*p[j];suffix*=v[j];}
        }
    }
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    Input h{};
    int n=h.n=stoi(argv[1]);
    if(n<3||n>31||n%2==0)return 2;
    RNG gen{stoull(argv[2])};
    h.t=(n-1)/2;
    U N=1;
    for(int i=0;i<h.t;i++)N*=3;
    Table table(n);
    cerr<<"order "<<n<<" paired rows "<<2*h.t<<" states "<<N<<" seed "<<argv[2]<<endl;
    for(int k=1;k<=stoi(argv[3]);k++){
        for(int i=0;i<h.t;i++)for(int j=0;j<n;j++)
            h.a[2*i][j]=h.a[2*i+1][j]=gen.sign();
        const int nt=(n>20?5:1);
        Vect results[5]{};
        vector<thread> pool;
        for(int i=0;i<nt;i++)pool.emplace_back(sum_vectors,cref(h),N*i/nt,N*(i+1)/nt,ref(results[i]));
        for(auto &job:pool)job.join();
        I c[D]{},target=I(1)<<(exponent(n)-exponent(n-1));
        Z bound=target;
        Z scale=Z(1)<<exponent(n-1);
        for(int j=0;j<n;j++){
            W p=0;
            for(int i=0;i<nt;i++)p+=results[i].a[j];
            if(p==W(1)<<127)throw runtime_error("range");
            Z a=(p>>127)?-Z(-p):Z(p);
            if(a%scale)throw runtime_error("not divisible");
            a/=scale;
            bound+=4*(a<0?-a:a);
            if(bound>INT64_MAX)throw runtime_error("range");
            c[j]=a;
        }
        if(k%100==0)cerr<<"trial "<<k<<endl;
        if(table.find(n,c,target,h.a[n-1])){
            ofstream f(argv[4]);
            f<<n<<" "<<(I(1)<<exponent(n))<<"\n";
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)f<<h.a[i][j]<<(j+1==n?'\n':' ');
            cerr<<"candidate at trial "<<k<<endl;
            return f.good()?0:2;
        }
    }
    return 1;
}
