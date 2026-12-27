#include <cmath>
#include <algorithm>
#include <cstdlib>
#include <cstdio>
using namespace std;
constexpr int MAXW=108;
constexpr int MAXD=112;
constexpr int MAXST=14;
struct Jet {
    double v, d[MAXW];
};
using Poly = Jet[MAXD];
extern "C" void run(int m,const int *ls,const int *rs,int w,int p,const double *z,double *out,double *J,double *h) {
    if(m+2>=MAXST||w>MAXW) abort();
    int deg[MAXST]={0,1};
    Poly b[MAXST]{};
    b[0][0].v=1;b[1][1].v=1;
    auto accum=[&](Jet& z,const Jet& a,const Jet& b){
      z.v+=a.v*b.v;
      for(int l=0;l<w;++l) z.d[l]+=a.d[l]*b.v+a.v*b.d[l];
    };
    auto subtr=[&](Jet& z,const Jet& a,const Jet& b){
      z.v-=a.v*b.v;
      for(int l=0;l<w;++l) z.d[l]-=a.d[l]*b.v+a.v*b.d[l];
    };
    auto mod=[&](Jet &v){
      if(p>1){
        v.v=fmod(v.v,p);
        for(int l=0;l<w;l++) v.d[l]=fmod(v.d[l],p);
      }
    };
    int n=0;
    auto operand=[&](int c,Poly& f){
       for(int k=1;k<=deg[c];++k) f[k]=b[c][k];
       for(int i=1;i<c;++i) {
         Jet v{};
         v.v=z[n]; v.d[n++]=1;
         for(int k=1;k<=deg[i];++k) accum(f[k],v,b[i][k]);
       }
    };
    int last=m+1;
    for (int t=2;t<=last;++t) {
      int l=ls[t-2],r=rs[t-2];
      int d=deg[t]=deg[l]+deg[r];
      if(d>=MAXD) abort();
      Poly f{},g{}; operand(l,f);operand(r,g);
      for(int i=1;i<=deg[l];++i)
        for(int j=1;j<=deg[r];++j) accum(b[t][i+j],f[i],g[j]);
      for(int i=1;i<=d;++i) mod(b[t][i]);
    }
    if (n!=w) abort();
    Poly& a=b[last];
    for(int t=last-1;t>=1;--t){
      Jet y=a[deg[t]];
      h[t]=-y.v;
      for(int i=1;i<=deg[t];++i){ subtr(a[i],y,b[t][i]);mod(a[i]); }
    }
    n=0;
    for(int i=1;i<deg[last];++i){
      if(find(deg+1,deg+last,i)!=deg+last) continue;
      out[n]=a[i].v;
      for(int j=0;j<w;++j) J[n*w+j]=a[i].d[j];
      ++n;
    }
}
