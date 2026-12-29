// Exact F_251 search for the quintic trace and quotient matrices.
// Counts are ordered by tag and then by kind. Kind 0 is full, 1 is a
// partial space, and 2 has a one-dimensional projection on the first block.
#define TR31_LIBRARY
#include "discover.cpp"

int main(int argc,char** argv) {
    if(argc<8) throw runtime_error("quintic PATH N H SEED (FULL PARTIAL ONE)*");
    const auto start=chrono::steady_clock::now();
    const int p=5,n=atoi(argv[2]),k=atoi(argv[3]);
    if (k<0||k>5||argc!=5+3*(k+1)||n<10||n>50) throw runtime_error("format");
    Vec h(5,0);
    for(int i=0;i<k;i++) h[i]=(i==4?n-20:5);
    if((k<5 && 5*k>n) || (k==5 && (h[4]<1 || h[4]>5))) throw runtime_error("last width");
    Stream rng{strtoull(argv[4],nullptr,10)};
    Table sets,X;Vec cols,tags,kinds,tmp;
    subsets(n,p,0,tmp,sets,h);
    for(int t=0;t<=k;t++) for(int kind=0;kind<=2;kind++)
    for(int j=0;j<atoi(argv[5+3*t+kind]);j++){
        if(kind==2&&(!k||t==1)) throw runtime_error("one-dimensional projection");
        int z=int(X.size()),left=t?(t-1)*5:0,right=left+(t?h[t-1]:0);
        Vec f(n*p,0),pivot(n,-1);
        int u=0;
        if(kind==2)pivot[0]=4;
        for(int i=kind==2?5:0;i<n && u<(kind==2?4:5);i++)
            if(i<left||i>=right)pivot[i]=u++;
        if(u<(kind==2?4:5))throw runtime_error("not enough pivots");
        for(int i=0;i<n;i++) {
            const bool on=left<=i&&i<right;
            for(int l=0;l<5;l++) {
                if(!on) {
                    if(pivot[i]>=0&&!(kind==1&&pivot[i]==4&&l<4))f[5*i+l]=pivot[i]==l;
                    else if(kind!=2||i>=5||l==4)f[5*i+l]=rng.next();
                }
                if(t&&!on)continue;
                if(kind==1&&l!=4)continue;
                if(kind==2&&l==4&&(t||i>=5))continue;
                if(!t&&pivot[i]>=0&&!(l==4&&pivot[i]==4))continue;
                cols.push_back((p*z+l)*n+i);
            }
        }
        tags.push_back(t);kinds.push_back(kind);X.push_back(f);
    }
    int r=int(sets.size()),c=int(cols.size());
    if(1LL*r*c>2100000000LL)throw runtime_error("matrix size");
    vector<float> a(size_t(r)*c,0);
    Vec lookup(X.size()*p*n,-1);
    for(int i=0;i<c;i++)lookup[cols[i]]=i;
    for(int i=0;i<r;i++)for(int z=0;z<(int)X.size();z++)
        for(int l=0;l<p;l++)for(int s=0;s<p;s++){
            int id=lookup[(z*p+l)*n+sets[i][s]];
            if(id==-1)continue;
            int b[16],a0=0;
            for(int u=0;u<5;u++)if(u!=s)for(int v=0;v<5;v++)if(v!=l)
                b[a0++]=X[z][sets[i][u]*5+v];
            auto pair=[&](int j,int k,int off)->int64_t {
                return b[off+j]*b[off+k+4]-b[off+k]*b[off+j+4];
            };
            int x=(pair(0,1,0)*pair(2,3,8)-pair(0,2,0)*pair(1,3,8)
                  +pair(0,3,0)*pair(1,2,8)+pair(1,2,0)*pair(0,3,8)
                  -pair(1,3,0)*pair(0,2,8)+pair(2,3,0)*pair(0,1,8)) % P;
            a[i*c+id]=mod((l+s)%2?-x:x);
        }
    auto answer=selectMinor(a,r,c,cols);
    if(answer.rows.size()==size_t(min(r,c))) {
        FILE *f=fopen(argv[1],"w");if(!f)throw runtime_error("file");
        fprintf(f,"-6 5 %d %zu %d %d %d %d %d %zu %d\n",n,X.size(),h[0],h[1],h[2],h[3],h[4],answer.rows.size(),answer.det);
        for(int z=0;z<(int)X.size();z++){fprintf(f,"%d %d ",tags[z],kinds[z]);show(f,X[z]);}
        show(f,answer.rows);show(f,answer.cols);fclose(f);
    }
    printf("%s %dx%d rank=%zu det=%d seed=%s %.3fs\n",argv[1],r,c,answer.rows.size(),answer.det,argv[4],
           chrono::duration<double>(chrono::steady_clock::now()-start).count());
    return answer.rows.size()==size_t(min(r,c))?0:1;
}
