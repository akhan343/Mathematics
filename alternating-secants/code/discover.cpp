// Generate integer plane frames and select a maximal independent minor over F_251.
// Compile with -DUSE_ACCELERATE -framework Accelerate on macOS.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <vector>
#ifdef USE_ACCELERATE
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#endif
using namespace std;
constexpr int P=251, B=128;
int mod(int z) {return (z%P+P)%P;}
int inv(int z) {int a=1; for(int k=249;k;k>>=1,z=z*z%P) if(k&1) a=a*z%P;return a;}
struct Stream {
    uint64_t s;
    int next(){s=s*6364136223846793005ULL+1442695040888963407ULL;return (s>>32)%P;}
};
struct Minor {vector<int> rows,cols; int det=1;};
void subtract_product(int r,int c,int d,const float *L,const float *U,float *A,int stride) {
    if (!r||!c||!d) return;
#ifdef USE_ACCELERATE
    cblas_sgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,r,c,d,-1,L,B,U,stride,1,A,stride);
#else
    for(int i=0;i<r;i++)for(int k=0;k<d;k++)for(int j=0;j<c;j++) A[i*stride+j]-=L[B*i+k]*U[k*stride+j];
#endif
}
// All panel factors are in [0,250]. At most 128 products since last reduction.
Minor selectMinor(vector<float>& a, int m,int n,vector<int> ids) {
    Minor out;
    vector<int> rows(m); iota(rows.begin(),rows.end(),0);
    vector<float> panel(B*m),L(B*m);
    int k=0;
    for(int j=0;j<n && k<m;j+=B) {
        int w=min(B,n-j), base=k;
        for(int i=k;i<m;i++)copy_n(&a[i*n+j],w,&panel[i*B]);
        for(int b=0;b<w && k<m;b++) {
            int z=k;
            while(z<m && !mod(int(panel[z*B+b])))++z;
            if (z==m) continue;
            if (z!=k) {
                swap(rows[k],rows[z]);
                swap_ranges(panel.begin()+k*B,panel.begin()+k*B+w,panel.begin()+z*B);
                swap_ranges(L.begin()+k*B,L.begin()+k*B+(k-base),L.begin()+z*B);
                swap_ranges(a.begin()+k*n+j+w,a.begin()+(k+1)*n,a.begin()+z*n+j+w);
            }
            int val=mod(int(panel[k*B+b])), iv=inv(val);
            out.det=out.det*val%P;
            out.rows.push_back(rows[k]); out.cols.push_back(ids[j+b]);
            for(int l=b+1;l<w;l++)panel[k*B+l]=mod(int(panel[k*B+l]));
            for(int i=k+1;i<m;i++){
                float t=mod(int(panel[i*B+b]))*iv%P;
                L[i*B+k-base]=t;
                if(t)for(int l=b+1;l<w;l++)panel[i*B+l]-=t*panel[k*B+l];
            }
            k++;
        }
        int end=j+w;
        if(end==n)break;
        for(int i=base;i<k;i++) {
            float *dst=&a[i*n];
            for(int l=base;l<i;l++) {
                float t=L[i*B+l-base];const float *src=&a[l*n];
                if(t)for(int b=end;b<n;b++)dst[b]-=t*src[b];
            }
            for(int b=end;b<n;b++)dst[b]=mod(int(dst[b]));
        }
        if(k<m)subtract_product(m-k,n-end,k-base,L.data()+k*B,&a[base*n+end],&a[k*n+end],n);
        for(size_t i=k;i<(size_t)m;i++)
            for(int b=end;b<n;b++)a[i*n+b]=mod(int(a[i*n+b]));
    }
    return out;
}
using Vec=vector<int>;
using Table=vector<Vec>;
void subsets(int n, int p, int lo, Vec& v,Table& out,const Vec& h) {
    if(p==0){
        int x=0;
        for(int d:h) {
            if(d && none_of(v.begin(),v.end(),[=](int i){return x<=i&&i<x+d;}))return;
            x+=d;
        }
        out.push_back(v);return;
    }
    for(int i=lo;i<=n-p;i++){v.push_back(i);subsets(n,p-1,i+1,v,out,h);v.pop_back();}
}
int det(int* a,int d) {
    if(d==2)return mod(a[0]*a[3]-a[1]*a[2]);
    int y=1;
    for(int i=0;i<d;i++){
        int l=i;
        while(l<d&&!a[l*d+i])++l;
        if(l==d)return 0;
        if(i!=l){y=P-y;for(int k=i;k<d;k++)swap(a[i*d+k],a[l*d+k]);}
        int iv=inv(a[i*d+i]);y=y*a[i*d+i]%P;
        for(int j=i+1;j<d;j++){
            int r=a[j*d+i]*iv%P;
            for(int k=i+1;k<d;k++)a[j*d+k]=mod(a[j*d+k]-r*a[i*d+k]);
        }
    }
    return y;
}
void show(FILE *f, const Vec& v){for(int i:v)fprintf(f,"%d ",i);fprintf(f,"\n");}
#ifndef TR31_LIBRARY
int main(int argc,char** argv){
    bool extended=argc==14;
    if(!extended&&argc!=12){fprintf(stderr,"usage: discover path p n h1 h2 h3 [h4] a b1 b2 b3 [b4] seed\n"); return 2;}
    auto start=chrono::steady_clock::now();
    int p=atoi(argv[2]), n=atoi(argv[3]); Vec h,counts;
    for(int i=4;i<=6+extended;i++)h.push_back(atoi(argv[i]));
    for(int i=7+extended;i<argc-1;i++)counts.push_back(atoi(argv[i]));
    Stream rng{strtoull(argv[argc-1],nullptr,10)};
    Table sets,X;Vec cols,tags,tmp;
    subsets(n,p,0,tmp,sets,h);
    for(int tag=0;tag<4+extended;tag++)for(int j=0;j<counts[tag];j++){
        int z=int(X.size()),left=tag?accumulate(h.begin(),h.begin()+tag-1,0):0;
        int right=left+(tag?h[tag-1]:0);
        Vec frame(n*p,0);int u=0;
        for(int i=0;i<n;i++) {
            if(i>=left&&i<right){
                for(int l=0;l<p;l++) cols.push_back((z*p+l)*n+i);
            } else if(u<p){
                if(!tag&&!u)cols.push_back(z*p*n+i);
                frame[i*p+u++]=1;
            } else {
                for(int l=0;l<p;l++) {
                    frame[i*p+l]=rng.next();
                    if(!tag)cols.push_back((z*p+l)*n+i);
                }
            }
        }
        if(u<p||p>12)throw runtime_error("unsupported degree");
        tags.push_back(tag);X.push_back(frame);
    }
    int r=sets.size(), c=cols.size();
    if(1LL*r*c>2100000000LL)throw runtime_error("matrix size");
    vector<float> a(size_t(r)*c,0);
    Vec lookup(X.size()*p*n,-1);for(int i=0;i<c;i++)lookup[cols[i]]=i;
    for(int i=0;i<r;i++) for(int z=0;z<(int)X.size();z++)
        for(int l=0;l<p;l++)for(int k=0;k<p;k++) {
            int id=lookup[(z*p+l)*n+sets[i][k]];
            if(id==-1)continue;
            int buf[144],idx=0;
            for(int u=0;u<p;u++)if(u!=k)for(int v=0;v<p;v++)if(v!=l)
                buf[idx++]=X[z][sets[i][u]*p+v];
            int x=det(buf,p-1);
            a[i*c+id]=((l+k)%2)?mod(-x):x;
        }
    auto answer=selectMinor(a,r,c,cols);
    FILE *f=fopen(argv[1],"w");if(!f)throw runtime_error("file");
    if(extended)fprintf(f,"-4 %d %d %zu %d %d %d %d %zu %d\n",p,n,X.size(),h[0],h[1],h[2],h[3],answer.rows.size(),answer.det);
    else fprintf(f,"%d %d %zu %d %d %d %zu %d\n",p,n,X.size(),h[0],h[1],h[2],answer.rows.size(),answer.det);
    for(int z=0;z<(int)X.size();z++){fprintf(f,"%d ",tags[z]);show(f,X[z]);}
    show(f,answer.rows);show(f,answer.cols);fclose(f);
    printf("%s %dx%d rank=%zu det=%d seed=%s %.3fs\n",argv[1],r,c,answer.rows.size(),answer.det,argv[argc-1],
           chrono::duration<double>(chrono::steady_clock::now()-start).count());
}
#endif
