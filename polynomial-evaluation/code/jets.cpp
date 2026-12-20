// Forward derivatives for the three centered monic charts. Discovery only.
#include <algorithm>
#include <cmath>
#include <cstdlib>
struct Jet {
    double v, d[27];
};
static inline void accum(Jet &z, const Jet &a, const Jet &b) {
    z.v += a.v*b.v;
    for(int j=0;j<27;j++) z.d[j] += a.v*b.d[j]+a.d[j]*b.v;
}
using Poly = Jet[33];
extern "C" void run(int shape, const double *z, double *y, double *J) {
    // Bases X, X^2, X^4, H, D, E, P. Index 0 is unused.
    Poly p[8]{};
    int deg[8]={0,1,2,4,8,12,16+4*shape,32};
    for(int i=1;i<5;i++) p[i][deg[i]].v=1;
    Jet t[27]{};
    for(int i=0;i<27;i++) t[i].v=z[i],t[i].d[i]=1;
    p[4][6]=t[0]; p[4][5]=t[1]; p[4][3]=t[2];
    int n=3;
    auto operand=[&](int a, Poly &q){
        for(int i=0;i<=deg[a];i++) q[i]=p[a][i];
        for(int b=1;b<a;b++){
            for(int i=1;i<=deg[b];i++) accum(q[i],p[b][i],t[n]);
            n++;
        }
    };
    auto gate=[&](int c,int a,int b){
        Poly f{},g{};
        operand(a,f); operand(b,g);
        for(int i=1;i<=deg[a];i++)
            for(int j=1;j<=deg[b];j++) accum(p[c][i+j],f[i],g[j]);
    };
    gate(5,3,4); gate(6,3+shape,5); gate(7,6-shape,6);
    for(int j=4;j<=6;j++){
        for(int i=1;i<=deg[j];i++) accum(p[7][i],p[j][i],t[n]);
        n++;
    }
    if(n!=27) std::abort();
    for(int i=0;i<27;i++){
        Jet &a=p[7][i==0?3:i+4];
        y[i]=a.v;
        std::copy_n(a.d,27,J+27*i);
    }
}
