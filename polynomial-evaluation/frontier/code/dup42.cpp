#include <cmath>
#include <algorithm>
#include <cstdlib>
#include <cstdio>
using namespace std;
constexpr int N=40;
struct Jet {
   double v,d[N];
   Jet(double a=0) : v(a),d{} {}
   Jet& operator+=(const Jet &a){v+=a.v; for(int i=0;i<N;++i)d[i]+=a.d[i]; return *this;}
   Jet& operator-=(const Jet &a){v-=a.v; for(int i=0;i<N;++i)d[i]-=a.d[i]; return *this;}
   Jet operator+(const Jet &a) const{ Jet j=*this; return j+=a; }
   Jet operator-(const Jet &a) const{ Jet j=*this; return j-=a; }
   Jet operator*(const Jet &a) const { Jet j(v*a.v); for(int i=0;i<N;++i)j.d[i]=d[i]*a.v+v*a.d[i]; return j; }
   Jet inv() const { Jet j(1/v); for(int i=0;i<N;++i)j.d[i]=-j.v*j.v*d[i]; return j; }
};
struct Poly {
 Jet a[45]; int n;
 Poly(int deg=0):n(deg){}
 void add(const Poly &b,const Jet &c){ for(int i=1;i<=b.n;++i)a[i]+=b.a[i]*c; }
 Poly operator*(const Poly&b) const {Poly z(n+b.n); for(int i=1;i<=n;++i)for(int j=1;j<=b.n;++j)z.a[i+j]+=a[i]*b.a[j];return z;}
};
extern "C" void run(const double *x,double *out,double *J,int mode) {
 Jet z[N];
 for(int i=0;i<N;++i){z[i].v=x[i];z[i].d[i]=1;}
 int n=0;
 Poly b[9];
 for(int i=1;i<=3;++i){ int k=i==3?4:i; b[i].n=k; b[i].a[k]=Jet(1.); }

 b[3].a[3]=z[0];
 b[4].n=6;b[4].a[6]=Jet(1.);b[4].a[5]=z[1];b[4].a[3]=z[2];n=3;
 auto fac=[&](int k){
    Poly q=b[k];
    for(int i=1;i<k;++i)q.add(b[i],z[n++]);
    return q;
 };
 Poly g=fac(4); b[5]=g*fac(4);

 Poly M=fac(5);
 Poly U=fac(4);
 Poly A(6), B(6);
 for(int i=1;i<=4;++i)A.add(b[i],z[n++]);
 for(int i=1;i<=4;++i)B.add(b[i],z[n++]);
 Jet T=z[n++]; if(mode==1)T=T*T;
 b[6]=M*U; b[6].add(A*B,Jet(1));
 b[7]=M*M; b[7].add(A*A,Jet(-1)); b[7].add(U*U,T);b[7].add(B*B,Jet(-1)*T);
 g=fac(6); Poly q=g*fac(7);
 for(int j=4;j<=7;++j)q.add(b[j],z[n++]);
 if(n!=N)abort();
 int r=0;
 q.a[3]-=q.a[4]*z[0];
 for(int i=3;i<=41;++i)if(i!=4){
    out[r]=q.a[i].v;
    for(int j=0;j<N;++j)J[r*N+j]=q.a[i].d[j];
    ++r;
 }
}
