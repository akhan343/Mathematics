// Fourier transform on {+1,-1}^n of the principal minor array
#include "minors.cpp"
void walsh(int n,double* m) {
    for(int h=1;h<(1<<n);h*=2)
        for(int j=0;j<(1<<n);j+=2*h)
            for(int i=j;i<j+h;++i){
                double a=m[i],b=m[i+h];m[i]=a+b;m[i+h]=a-b;
            }
}
extern "C" double signed_loss(int n,const double *a,double *d,double r,double *worst) {
    double m[1<<N],g[1<<N];
    double f=0;
    calc(n,a,m);
    std::copy(m,m+(1<<n),g);
    walsh(n,g);
    *worst=1;
    for(int i=0;i<(1<<n);i++) {
        *worst=std::min(*worst,g[i]);
        g[i]=std::min(0.,g[i]-r);
        f+=g[i]*g[i];
    }
    walsh(n,g);
    back(n,a,m,g,d);
    return f/2;
}
