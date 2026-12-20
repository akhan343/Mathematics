// Full-matrix check for 1 <= n <= 36. Emits two residues of 2^(n-1) per(A).
// Build with a C++17 compiler supporting __int128.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <thread>
#include <vector>
#include <string>

using U = uint64_t;
using W = __uint128_t;
using I = int64_t;
using Row = std::array<int8_t,36>;
struct Acc {
    W a = 0, b = 0;
    void add(I x, I y, I z) {
        // Unsigned product magnitudes. All three signed inputs fit, since 36^12 < 2^63.
        bool neg = (x ^ y ^ z) < 0;
        U u = x<0 ? -x:x, v = y<0 ? -y:y, w = z<0 ? -z:z;
        W t = W(u)*v;
        W low = W(U(t))*w;
        W high = (t>>64)*w + (low>>64);
        // 2^64 = d modulo 2^64-d. Absolute sum of reduced terms < 2^103.
        W p = W(U(low)) + U(high) + (high>>64);
        W q = W(U(low)) + 3*W(U(high)) + 9*(high>>64);
        if (neg) { a -= p; b -= q; } else { a += p; b += q; }
    }
    static U finish(W s, U d) {
        U m = U(0)-d;
        if (s>>127) return (m-U((-s)%m))%m;
        return s%m;
    }
};

Acc part(int n, const Row* a, U first, U stop) {
    Row r;
    r.fill(1);
    U g = first ^ (first>>1);
    for (int j=0;j<n;j++) {
        int t=0;
        for (int i=0;i<n;i++) t += (g>>i)&1 ? -a[i][j] : a[i][j];
        r[j]=t;
    }
    Acc s;
    for (U k=first;k<stop;k++) {
        if(k!=first) {
            int i=__builtin_ctzll(k);
            int c=((k>>(i+1))&1) ? 2 : -2;
            for(int j=0;j<36;j++) r[j]+=c*a[i][j];
        }
        // Padded columns have value one and change by zero.
        I x=(k&1)?-1:1, y=1, z=1;
        for(int j=0;j<12;j++) { x*=r[j]; y*=r[j+12]; z*=r[j+24]; }
        s.add(x,y,z);
    }
    return s;
}

int main(int argc, char**argv) {
    for(int f=1;f<argc;f++) {
        std::ifstream in(argv[f]);
        int n; I claim;
        if(!(in>>n>>claim) || n<1 || n>36) return 2;
        Row a[36]{};
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
            int z;
            if(!(in>>z) || (z!=1 && z!=-1)) return 2;
            a[i][j]=z;
        }
        std::string extra;
        if(in>>extra) return 2;
        const int count = n>=21 ? 5:1;
        U N=U(1)<<(n-1);
        std::vector<std::thread> workers;
        std::vector<Acc> ans(count);
        for(int i=0;i<count;i++)
            workers.emplace_back([&,i]{ans[i]=part(n,a,N*i/count,N*(i+1)/count);});
        Acc total;
        for(int i=0;i<count;i++) {
            workers[i].join();
            total.a+=ans[i].a; total.b+=ans[i].b;
        }
        std::cout<<n<<" "<<claim<<" "<<Acc::finish(total.a,1)<<" "
                 <<Acc::finish(total.b,3)<<std::endl;
    }
}
