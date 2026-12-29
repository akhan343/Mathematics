// Standalone rigorous certificate checker. C++17 + signed 128-bit integers.
// See README.md for the perturbation estimates and proof of the tests.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <vector>

using i32 = std::int32_t;
using i64 = std::int64_t;
using Wide = __int128_t;
constexpr i64 D = 1LL<<22, Q = 1LL<<36, S = 1LL<<16;
constexpr int maxdim = 16384;

static void check(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}
static Wide mag(Wide v) { return v<0 ? -v : v; }
struct Z { i64 x,y; };
struct Product { Wide x,y; };
static Product prod(Z a, Z b) { // times the conjugate
    return {Wide(a.x)*b.x+Wide(a.y)*b.y,Wide(a.y)*b.x-Wide(a.x)*b.y};
}
static Z anchor() {
    i64 r;
    check(bool(std::cin>>r) && -2*D<=r && r<=2*D+1, "invalid phase");
    const i64 neg = r%2!=0, p = (r-neg)/2, sign = 1-2*neg;
    const i64 den = D*D+p*p;
    return {i64(Wide(Q)*sign*(D*D-p*p)/den),i64(Wide(Q)*sign*2*p*D/den)};
}
static i32 grid(Wide t) {
    constexpr Wide div = Wide(Q)*Q/S;
    Wide v = (t+(t<0?-div/2:div/2))/div;
    check(mag(v)<=8*S,"J out of range");
    return i32(v);
}
template<int B>
static void dots(i64 (&r)[B],int sign,const i32* first,int stride,const i32* b,int n) {
    i64 t[B]={};
    for (int k=0;k<n;k++)
        for (int j=0;j<B;j++) t[j]+=i64(first[j*stride+k])*b[k];
    for (int j=0;j<B;j++) r[j]+=sign*t[j];
}
static i64 isqrt(i64 v) {
    i64 lo=0,hi=1LL<<28;
    while (hi-lo>1) {
        i64 mid=(hi+lo)/2;
        if (mid*mid<=v) lo=mid; else hi=mid;
    }
    return lo;
}
static i64 rounddiv(i64 v,i64 d) {
    return (v+(v<0?-d/2:d/2))/d;
}

// C and the lower triangle of L share rows. C is the integer Jacobian centre.
// R=CC^T-(5d/16)S^2 I-LL^T must have row sums of absolute values < d S^2/32.
static i64 rank_test(std::vector<i32>& rows,int d,int m,int stride) {
    const int n=d-1;
    const i64 cap=64*m*S*S, shift=5*d*S*S/16, budget=d*S*S/32;
    std::vector<i64> error(n),ss(n);
    auto step=[&](int i,int j,i64 rem) {
        auto a=rows.data()+i*stride;
        auto b=rows.data()+j*stride;
        if (i==j) rem-=shift;
        check(i!=j || rem>0,"Cholesky pivot");
        i64 q=i==j ? isqrt(rem) : rounddiv(rem,b[m+j]);
        check(std::abs(q)<(1LL<<28) && ss[i]+q*q<=cap,"L out of range");
        ss[i]+=q*q;
        a[m+j]=i32(q);
        i64 e=std::abs(rem-q*b[m+j]);
        error[i]+=e;
        if (j!=i) error[j]+=e;
        check(error[i]<budget && error[j]<budget,"Gram error");
    };
    auto block=[&](int i,int j,auto& rem) {
        auto a=rows.data()+i*stride;
        auto b=rows.data()+j*stride;
        dots(rem,1,a,stride,b,m);
        dots(rem,-1,a+m,stride,b+m,j);
        for(int k=0;k<int(std::size(rem));k++) step(i+k,j,rem[k]);
    };
    // Advance adjacent rows together to reuse the earlier rows.
    constexpr int lanes = 4; // Setting this to 1 recovers the scalar loop.
    for (int first=0;first<n;first+=lanes) {
        int split=first+lanes<=n ? first : 0;
        for (int j=0;j<split;j++) {
            i64 rem[lanes]={};
            block(first,j,rem);
        }
        for (int i=first;i<std::min(first+lanes,n);i++)
            for (int j=split;j<=i;j++) {
                i64 rem[1]={};
                block(i,j,rem);
            }
    }
    return *std::max_element(error.begin(),error.end());
}
static void certify(int d) {
    check(2<=d && d<=maxdim,"unsupported dimension");
    int n=d-1,h=n/2,m=h+n;
    check(4096LL*n*m<=d*S*S,"grid too coarse");
    std::vector<Z> a(d),b(d);
    b[0]={Q,0};
    for (int t=1;t<=h;t++) {
        a[t]=anchor();
        a[d-t]={a[t].x,-a[t].y};
    }
    if (d%2==0) a[d/2]={Q,0};
    for (int t=1;t<d;t++) b[t]=anchor();

    const int stride=(m+n+15)/16*16;
    std::vector<i32> rows(n*stride);
    Wide fmax=0;
    for (int s=1;s<=d/2;s++) {
        Wide fx=0,fy=0;
        auto rx=rows.data()+(s-1)*stride;
        for (int t=0;t<d;t++) {
            int plus=(t+s)%d,minus=(t+d-s)%d;
            auto pa=prod(a[t],a[plus]),pb=prod(b[t],b[plus]);
            fx+=pa.x+pb.x; fy+=pa.y+pb.y;
            auto col=[&](int k,int c,Product p, Product q) {
                rx[k]=grid(c*(q.y-p.y));
                if (s<=h) rx[k+(d/2)*stride]=grid(c*(p.x-q.x));
            };
            if (t>=1 && t<=h) col(t-1,4,pa,prod(a[minus],a[t]));
            if (t>=1) col(h+t-1,2,pb,prod(b[minus],b[t]));
        }
        fmax=std::max(fmax,std::max(mag(fx),mag(fy)));
    }
    // Report the upper bound as an integer multiple of 2^-36.
    Wide up=(fmax+Q-1)/Q+8*d;
    check(up*1024<=Q,"anchor residual");
    i64 err=rank_test(rows,d,m,stride);
    std::cout<<d<<','<<i64(up)<<','<<err<<'\n'<<std::flush;
}
int main(int argc,char** argv) {
    int d=0;
    try {
        check(argc==3,"usage: verify FIRST LAST < anchors");
        int first=std::stoi(argv[1]),last=std::stoi(argv[2]);
        check(2<=first && first<=last && last<=maxdim,"bad range");
        std::cout<<"d,residual_units_2m36,gram_error_units_2m32\n";
        for (int i=first;i<=last;i++) {
            check(bool(std::cin>>d) && d==i,"missing or unexpected dimension");
            certify(d);
        }
        std::cin>>std::ws;
        check(std::cin.eof(),"trailing data");
    } catch (const std::exception& e) {
        std::cerr<<"FAILED at d="<<d<<" ("<<e.what()<<")\n";
        return 1;
    }
}
