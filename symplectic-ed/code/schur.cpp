// Numerical discovery only. Paths may fail or switch. Certification uses verify.py.
// METHOD 1, 2, 3, 5 use the 28-variable update.
// METHOD 4, 6 solve in original coordinates. METHOD 7, 8 switch on the return leg.
#if !defined(METHOD) || METHOD < 1 || METHOD > 8
#error "Compile with -DMETHOD=1 through -DMETHOD=8"
#endif
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <atomic>
#include <thread>
#include <vector>
using C = std::complex<double>;
struct M {
    C a[8][8]{};
    C* operator[](int i){return a[i];}
    const C* operator[](int i) const {return a[i];}
};
static M operator*(const M &a,const M &b){
    M c;
    for(int i=0;i<8;++i)for(int j=0;j<8;++j)for(int k=0;k<8;++k)c[i][k]+=a[i][j]*b[j][k];
    return c;
}
static M operator-(const M &a,const M &b){
    M c;
    for(int i=0;i<8;++i)for(int j=0;j<8;++j)c[i][j]=a[i][j]-b[i][j];
    return c;
}
static M tr(const M&a){
    M b;
    for(int i=0;i<8;++i)for(int j=0;j<8;++j)b[i][j]=a[j][i];
    return b;
}
static M J(const M&a){
    M b;
    for(int i=0;i<8;++i)for(int j=0;j<8;++j)b[i][j]=i<4?a[i+4][j]:-a[i-4][j];
    return b;
}
static M axpy(const M&a,double t,const M&b){
    M c;
    for(int i=0;i<8;++i)for(int j=0;j<8;++j)c[i][j]=a[i][j]+t*b[i][j];
    return c;
}
static double size2(const M &x){
    double m=0;
    for(auto &row:x.a)for(auto t:row)m+=std::norm(t);
    return m;
}
template<int n,int r> static bool solve(C (&a)[n][n+r]){
    for(int k=0;k<n;++k){
        int p=k;
        for(int i=k+1;i<n;++i)if(std::norm(a[i][k])>std::norm(a[p][k]))p=i;
        if(!(std::norm(a[p][k])>1e-40))return false;
        if(p!=k)for(int j=k;j<n+r;++j)std::swap(a[k][j],a[p][j]);
        C v=C(1)/a[k][k];
        for(int j=k+1;j<n+r;++j)a[k][j]*=v;
        for(int i=k+1;i<n;++i){
#if METHOD == 1 || METHOD == 2 || METHOD == 3 || METHOD == 4 || METHOD == 5
            C s=a[i][k];
#elif METHOD == 6 || METHOD == 7 || METHOD == 8
            C s=a[i][k]; if(s==C(0)) continue;
#endif
            for(int j=k+1;j<n+r;++j)a[i][j]-=s*a[k][j];
        }
    }
    for(int i=n-1;i>=0;--i)for(int j=i+1;j<n;++j)
        for(int k=n;k<n+r;++k)a[i][k]-=a[i][j]*a[j][k];
    return true;
}
static M eye(){
    M u;for(int i=0;i<8;++i)u[i][i]=1;
    return u;
}
static const M form=J(eye());
struct State{M x,s;};
#if METHOD != 4 && METHOD != 6
// Linearize X + J X S = U, X^t J X = J. Eliminate the 64 X increments.
static bool move(State&y,const M&u,bool tangent,double &rel){
    const M &x=y.x,&s=y.s;
    C b[8][16]{};
    M g=s*s;
    for(int i=0;i<8;++i){
        for(int j=0;j<8;++j)b[i][j]=g[i][j];
        b[i][i]+=1;
        b[i][8+i]=1;
    }
    if(!solve<8,8>(b))return false;
    M t;
    for(int i=0;i<8;++i)for(int j=0;j<8;++j)t[i][j]=b[i][8+j];
    M st=s*t,xt=tr(x),jx=J(x),k=xt*jx,m=xt*x;
    M r=tangent?u:u-x-jx*s;
    M d=r*t-J(r)*st,h=xt*J(d);
    C b2[28][29];
    int z=0;
    for(int i=0;i<8;++i)for(int j=i+1;j<8;++j){
        int l=0;
        for(int a=0;a<8;++a)for(int c=a+1;c<8;++c)
            b2[z][l++]=m[i][a]*t[c][j]-m[i][c]*t[a][j]-k[i][a]*st[c][j]+k[i][c]*st[a][j]
                       -m[j][a]*t[c][i]+m[j][c]*t[a][i]+k[j][a]*st[c][i]-k[j][c]*st[a][i];
        b2[z++][28]=(tangent?C(0):form[i][j]-k[i][j])-h[i][j]+h[j][i];
    }
    if(!solve<28,1>(b2))return false;
    M ds;
    z=0;
    for(int i=0;i<8;++i)for(int j=i+1;j<8;++j){
        ds[i][j]=b2[z++][28];ds[j][i]=-ds[i][j];
    }
    M dx=d-jx*ds*t-x*ds*st;
    rel=size2(dx)/(1+size2(x));
#if METHOD == 1 || METHOD == 2
    if(!(rel<4.0))return false;
#elif METHOD == 3 || METHOD == 5 || METHOD == 7 || METHOD == 8
    if(!(rel<16.0))return false;
#endif
    y={axpy(x,1,dx),axpy(s,1,ds)};
    return true;
}
#endif
#if METHOD == 4 || METHOD >= 6
// Linear solve in the original equations, retaining the same continuation driver.
#if METHOD == 4 || METHOD == 6
static bool move(State &y, const M &u, bool tangent, double &rel){
#elif METHOD == 7 || METHOD == 8
static bool direct(State &y, const M &u, bool tangent, double &rel){
#endif
    M &x=y.x;
    M a=J(x),b=x*form,c=tangent?u:u-x;
    C mat[64][65]{};
    int z=0;
    for(int i=0;i<8;++i)for(int j=i+1;j<8;++j){
        C *w=mat[z++];
        w[64]=tangent?C(0):form[i][j];
        for(int k=0;k<8;++k){
            w[k*8+i]=a[k][j];
            w[k*8+j]=-a[k][i];
            if(!tangent)w[64]-=x[k][i]*a[k][j];
        }
    }
    for(int i=0;i<8;++i)for(int j=i;j<8;++j){
        C *w=mat[z++];
        for(int k=0;k<8;++k){
            w[64]-=c[k][i]*b[k][j]+c[k][j]*b[k][i];
            w[k*8+i]-=b[k][j];w[k*8+j]-=b[k][i];
            C l=tangent?y.s[k][i]-x[k][i]:c[k][i];
            C r=tangent?y.s[k][j]-x[k][j]:c[k][j];
            w[k*8+(j^4)]+=(j<4?-l:l);
            w[k*8+(i^4)]+=(i<4?-r:r);
        }
    }
    if(!solve<64,1>(mat))return false;
    M dx;
    for(int i=0;i<64;++i)dx[i/8][i%8]=mat[i][64];
    rel=size2(dx)/(1+size2(x));
    if(!(rel<16))return false;
    x=axpy(x,1,dx);
    return true;
}
#endif
#if METHOD == 1 || METHOD == 2 || METHOD == 3 || METHOD == 4 || METHOD == 5 || METHOD == 6
static bool leg(State&y,const M &a,const M &b,int &work,int cap){
#elif METHOD == 7 || METHOD == 8
static bool leg(State&y,const M &a,const M &b,int &work,int cap,bool last=false){
    bool orig=false;
#endif
    M v=b-a;
#if METHOD == 1
    double t=0,h=.24;
#elif METHOD == 2 || METHOD == 3 || METHOD == 4 || METHOD == 5 || METHOD == 6 || METHOD == 7 || METHOD == 8
    double t=0,h=.13;
#endif
#if METHOD == 1 || METHOD == 2 || METHOD == 3 || METHOD == 5
    while(t<1){
        if(work>cap || h<1e-7)return false;
        h=std::min(h,1-t);
        M u=axpy(a,t+h,v);
        State test=y;
        double d;
#elif METHOD == 4 || METHOD == 6
    while(t<1){
        if(work>cap || h<1e-7)return false;
        h=std::min(h,1-t);
        M u=axpy(a,t+h,v);
        State test=y;test.s=axpy(a,t,v);
        double d;
#elif METHOD == 7
    while(t<1){
        if(work>cap || h<1e-7)return false;
        h=std::min(h,1-t);
        M u=axpy(a,t+h,v);
        if(last&&t>.47&&size2(y.x)>3200.0)orig=true;
        State test=y;
        if(orig)test.s=axpy(a,t,v);
        auto step=orig?direct:move;
        double d;
#elif METHOD == 8
    while(t<1){
        if(work>cap || h<1e-7)return false;
        h=std::min(h,1-t);
        M u=axpy(a,t+h,v);
        if(last&&t>.37&&size2(y.x)>1500.0)orig=true;
        State test=y;
        if(orig)test.s=axpy(a,t,v);
        auto step=orig?direct:move;
        double d;
#endif
#if METHOD == 1
        ++work;
        bool ok=false;
        int j=0;
        if(move(test,axpy(M{},h,v),true,d)){
            for(;j<7;++j){
                ++work;
                if(!move(test,u,false,d))break;
                if(d<2.e-15){ok=true;break;}
            }
        }
        if(!ok){h*=.4;continue;}
#elif METHOD == 2
        ++work;
        bool ok=false;
        int j=0;
        if(move(test,axpy(M{},h,v),true,d)){
            for(;j<7;++j){
                ++work;
                if(!move(test,u,false,d))break;
                if(d<(t+h>=1?3.e-12:2.e-8)){ok=true;break;}
            }
        }
        if(!ok){h*=.4;continue;}
#elif METHOD == 3 || METHOD == 5
        ++work;
        bool ok=false;
        int j=0;
        if(move(test,axpy(M{},h,v),true,d)){
            for(;j<6;++j){
                ++work;
                if(!move(test,u,false,d))break;
                if(d<5.e-6){ok=true;break;}
            }
        }
        if(!ok){h*=.4;continue;}
#elif METHOD == 4
        ++work;
        bool ok=false;
        int j=0;
        if(move(test,axpy(M{},h,v),true,d)){
            for(;j<6;++j){
                ++work;
                if(!move(test,u,false,d))break;
                if(d<(t+h>=1?1.e-13:1.e-7)){ok=true;break;}
            }
        }
        if(!ok){h*=.4;continue;}
#elif METHOD == 6
        ++work;
        bool ok=false;
        int j=0;
        if(move(test,axpy(M{},h,v),true,d)){
            for(;j<8;++j){
                ++work;
                if(!move(test,u,false,d))break;
                if(d<(t+h>=1?1.e-8:1.e-5)){ok=true;break;}
            }
        }
        if(!ok){h*=.4;continue;}
#elif METHOD == 7 || METHOD == 8
        ++work;
        bool ok=false;
        int j=0;
        if(step(test,axpy(M{},h,v),true,d)){
            for(;j<8;++j){
                ++work;
                if(!step(test,u,false,d))break;
                if(d<(last&&t+h>=1?3.e-9:2.e-6)){ok=true;break;}
            }
        }
        if(!ok){if(last&&t>.6&&h<.01&&!orig)orig=true;else h*=.4;continue;}
#endif
        y=test;
        t+=h;
#if METHOD == 1
        h*=j<=2?1.7:j==3?1.22:j==4?1.:.78;
#elif METHOD == 2
        h*=j<=2?1.7:j==3?1.30:j==4?1.05:.83;
#elif METHOD == 3 || METHOD == 4 || METHOD == 5 || METHOD == 7 || METHOD == 8
        h*=j<=2?1.8:j==3?1.35:j==4?1.13:.94;
#elif METHOD == 6
        h*=j<=2?1.9:j==3?1.4:j==4?1.15:.93;
#endif
#if METHOD == 1 || METHOD == 2 || METHOD == 3 || METHOD == 4 || METHOD == 5 || METHOD == 6
    }
    return true;
}
static int loop(M &x,const M &u,const M &a,const M &b,int cap){
    M s=J(tr(x)*(x-u));
    State y={x,axpy(M{},.5,s-tr(s))};
    int work=0;
    if(!leg(y,u,a,work,cap)||!leg(y,a,b,work,cap)||!leg(y,b,u,work,cap))return -work;
    x=y.x;
#elif METHOD == 7 || METHOD == 8
    }
    return true;
}
static int loop(M &x,const M &u,const M &a,const M &b,int cap){
    M s=J(tr(x)*(x-u));
    State y={x,axpy(M{},.5,s-tr(s))};
    int work=0;
    if(!leg(y,u,a,work,cap)||!leg(y,a,b,work,cap)||!leg(y,b,u,work,cap,true))return -work;
    x=y.x;
#endif
    return work;
}
extern "C" void explore(int n,int threads,M*x,const M*u,const M*ab,int*cost,int cap){
    std::atomic<int> i{0};
    std::vector<std::thread> jobs;
    for(int j=0;j<threads;++j)jobs.emplace_back([&]{
        for(;;){
            int k=i++;
            if(k>=n)break;
            cost[k]=loop(x[k],*u,ab[2*k],ab[2*k+1],cap);
        }
    });
    for(auto&job:jobs)job.join();
}

