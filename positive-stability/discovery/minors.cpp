// Forward and reverse accumulation through recursive Schur complements.
// Shift every pivot by 1 during recursion, undo the shifts by subset inversion.
#include <cmath>
#include <algorithm>
constexpr int N=15;
void calc(int n,const double* a,double* m){
    if(n==0){*m=1; return;}
    int t=n-1, h=1<<t;
    double p=a[0]+1, b[N*N],c[N*N];
    for(int i=0;i<t;i++)for(int j=0;j<t;j++){
        int k=i*t+j;
        b[k]=a[(i+1)*n+j+1]; c[k]=b[k]-a[n*(i+1)]/p*a[j+1];
    }
    calc(t,b,m);
    calc(t,c,m+h);
    for(int i=0;i<h;i++) m[i+h]=p*m[i+h]-m[i];
}
void back(int n,const double* a,double* m,double* g,double* d){
    if(n==0)return;
    int t=n-1,h=1<<t;
    double p=a[0]+1,b[N*N],c[N*N],db[N*N]={},dc[N*N]={};
    for(int i=0;i<t;i++)for(int j=0;j<t;j++){
        int k=i*t+j;
        b[k]=a[(i+1)*n+j+1]; c[k]=b[k]-a[n*(i+1)]/p*a[j+1];
    }
    for(int i=0;i<h;i++){
        m[i+h]=(m[i+h]+m[i])/p;
        d[0]+=m[i+h]*g[i+h];
        g[i]-=g[i+h]; g[i+h]*=p;
    }
    back(t,b,m,g,db); back(t,c,m+h,g+h,dc);
    for(int i=0;i<t;i++)for(int j=0;j<t;j++){
        int k=i*t+j;
        d[(i+1)*n+j+1]+=db[k]+dc[k];
        d[n*(i+1)]-=dc[k]*a[j+1]/p;
        d[j+1]-=dc[k]*a[n*(i+1)]/p;
        d[0]+=dc[k]*a[n*(i+1)]/p*a[j+1]/p;
    }
}
extern "C" double loss(int n,double* a,double* d,double r,double* worst){
    double m[1<<N],g[1<<N],s=0;
    calc(n,a,m); *worst=1;
    for(int i=0;i<1<<n;i++){
        *worst=std::min(*worst,m[i]);
        g[i]=std::min(0.,m[i]-r);
        s+=g[i]*g[i];
    }
    back(n,a,m,g,d);
    return s/2;
}
extern "C" void calc_all(int n,const double* a,double* m){calc(n,a,m);}
extern "C" void reverse_all(int n,const double* a,double* m,double* g,double* d){back(n,a,m,g,d);}
