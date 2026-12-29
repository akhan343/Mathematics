// Exact replay for multiplier-invariant cyclic pairs. See arithmetic.md.
// Build with c++ -O3 -std=c++17 verify.cpp -o verify (GCC or Clang).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Int = std::int64_t;
using Wide = __int128_t;
constexpr Int D = Int(1)<<50, U = Int(1)<<53, S = Int(1)<<30;

void require(bool test, const char *reason) {
    if (!test) throw std::runtime_error(reason);
}
Wide magnitude(Wide x) { return x<0 ? -x : x; }
std::string natural(Wide x) {
    std::string s;
    do { s.push_back(char('0'+x%10)); x/=10; } while (x);
    return std::string(s.rbegin(),s.rend());
}
Wide nearest(Wide x, Wide d) { return (x+(x<0 ? -d/2 : d/2))/d; }

int powmod(int a,int n,int m) {
    int x=1;
    for (;n;n/=2) {
        if (n%2) x=x*a%m;
        a=a*a%m;
    }
    return x;
}
std::vector<int> subgroup(int d) {
    std::vector<std::pair<int,int>> conditions;
    int n=d;
    for (int p=3;p<=n;p+=2) if (n%p==0) {
        int q=1,f=p-1;
        do { q*=p; n/=p; } while (n%p==0);
        while (f%2==0) f/=2;
        conditions.emplace_back(q,f);
    }
    std::vector<int> units;
    for (int i=1;i<d;++i) if (std::gcd(i,d)==1) {
        bool ok=true;
        for (auto [q,f]: conditions)
            if (powmod(i,f,q)!=1) { ok=false; break; }
        if (ok) units.push_back(i);
    }
    return units;
}
struct Orbits {
    std::vector<int> label, rep;
    Orbits(int d,int k) : label(d,-1) {
        auto units=subgroup(d);
        label[0]=0;
        for (int s=1;s<d;++s) if (label[s]==-1) {
            int id=2*int(rep.size())+1;
            rep.push_back(s);
            for (int u: units) {
                int j=s*u%d;
                require(j>0 && (label[j]==-1 || label[j]==id)
                       && (label[d-j]==-1 || label[d-j]==id+1),"orbit collision");
                label[j]=id;
                label[d-j]=id+1;
            }
        }
        require(2*int(rep.size())==k,"orbit count");
        for (int j=1;j<d;++j) {
            int id=label[j];
            require(id>0 && id<=k && label[d-j]==id+(id%2 ? 1 : -1),
                    "unpaired label");
        }
        // Every nonzero index was assigned as +-u*rep for a unit u.
        for (int u: units)
            for (int j=1;j<d;++j)
                require(label[u*j%d]==label[j],"label not invariant");
    }
};


struct Z { Int x,y; };
struct Pair { Wide x,y; };
Pair product(Z a,Z b) { // a times the complex conjugate of b
    return {Wide(a.x)*b.x+Wide(a.y)*b.y,Wide(a.y)*b.x-Wide(a.x)*b.y};
}
Int trunc_grid(Wide a,Wide den) {
    Wide rem=magnitude(a);
    Int q=Int(rem/den);
    rem%=den;
    for (int j=0;j<53;++j) {
        q*=2;
        rem*=2;
        if (rem>=den) { ++q; rem-=den; }
    }
    return a<0 ? -q : q;
}
Z anchor(std::istream &in) {
    Int r;
    require(bool(in>>r) && -2*D<=r && r<=2*D+1,"invalid anchor");
    int e=r%2!=0;
    Wide p=(r-e)/2, sign=1-2*e;
    Wide t=Wide(D)*D, den=t+p*p;
    return {trunc_grid(sign*(t-p*p),den),trunc_grid(sign*2*D*p,den)};
}
Int grid(Wide x) {
    Wide q=nearest(x,Wide(U)*U/S);
    require(magnitude(q)<(Wide(1)<<47),"Jacobian entry");
    return Int(q);
}

// Compute a rounded integer triangular factor and check each residual entry
// against the original unrounded integer dot products.
Int isqrt(Wide x) {
    Int lo=0,hi=Int(1)<<60;
    while (hi-lo>1) {
        Int v=(lo+hi)/2;
        if (Wide(v)*v<=x) lo=v; else hi=v;
    }
    return lo;
}
template<int B>
void dot(Wide (&sum)[B],const Int *a,int stride,const Int *b,int n) {
    for (int t=0;t<n;++t)
        for (int j=0;j<B;++j) sum[j]+=Wide(a[j*stride+t])*b[t];
}
Wide gram(std::vector<Int> &rows,int k,int m,Wide H) {
    const int stride=m+k;
    const Wide shift=5*H/16,limit=H/32;
    std::vector<Wide> errors(k);
    auto block=[&](int i,int j,auto &rem,auto &sub) {
        Int *a=rows.data()+i*stride;
        Int *b=rows.data()+j*stride;
        dot(rem,a,stride,b,m);
        dot(sub,a+m,stride,b+m,j);
        for (int p=0;p<int(std::size(rem));++p) {
            int r=i+p;
            Wide x=rem[p]-sub[p]-(r==j ? shift : 0);
            require(r!=j || x>0,"nonpositive shifted pivot");
            Wide q=r==j ? isqrt(x) : nearest(x,b[m+j]);
            require(magnitude(q)<(Wide(1)<<51),"triangular entry");
            a[p*stride+m+j]=Int(q);
            Wide err=magnitude(x-q*b[m+j]); // On the diagonal b[m+j] is now q.
            errors[r]+=err;
            if (j!=r) errors[j]+=err;
            require(errors[r]<=limit && errors[j]<=limit,"Gram residual");
        }
    };
    // Earlier complete rows can be shared by all lanes. Inside the diagonal
    // block each row finishes before the next row needs its diagonal entry.
    constexpr int lanes=4;
    for (int i=0;i<k;i+=lanes) {
        int split=(i+lanes<=k) ? i : 0;
        for (int j=0;j<split;++j) {
            Wide rem[lanes]={},sub[lanes]={};
            block(i,j,rem,sub);
        }
        for (int r=i;r<std::min(k,i+lanes);++r)
            for (int j=split;j<=r;++j) {
                Wide rem[1]={},sub[1]={};
                block(r,j,rem,sub);
            }
    }
    return *std::max_element(errors.begin(),errors.end());
}

void verify(std::istream &in,int d,int k) {
    require(4097<=d && d<=8191 && d%2==1,"unsupported dimension");
    require(k>=2 && k<=8192 && k%2==0,"unsupported equation count");
    const int half=k/2,m=half+k,stride=m+k;
    Orbits orb(d,k);
    std::vector<Z> ac(k+1),bc(k+1),a(d),b(d);
    for (int l=1;l<=k;l+=2) {
        ac[l]=anchor(in);
        ac[l+1]={ac[l].x,-ac[l].y};
    }
    bc[0]={U,0};
    for (int l=1;l<=k;++l) bc[l]=anchor(in);
    in>>std::ws;
    require(in.eof(),"trailing data");
    for (int t=0;t<d;++t) { a[t]=ac[orb.label[t]]; b[t]=bc[orb.label[t]]; }
    std::vector<Int> rows(k*stride);
    Wide fmax=0;
    for (int i=0;i<half;++i) {
        int s=orb.rep[i];
        Wide fx=0,fy=0;
        std::vector<Pair> col(m);
        auto add=[&](int j,int c,Pair v,Pair w) {
            col[j].x+=c*(w.y-v.y);
            col[j].y+=c*(v.x-w.x);
        };
        for (int t=0;t<d;++t) {
            int plus=(t+s)%d,minus=(t+d-s)%d,l=orb.label[t];
            Pair va=product(a[t],a[plus]),vb=product(b[t],b[plus]);
            fx+=va.x+vb.x;
            fy+=va.y+vb.y;
            if (l%2) add(l/2,4,va,product(a[minus],a[t]));
            if (l) add(half+l-1,2,vb,product(b[minus],b[t]));
        }
        fmax=std::max(fmax,std::max(magnitude(fx),magnitude(fy)));
        for (int j=0;j<m;++j) {
            rows[2*i*stride+j]=grid(col[j].x);
            rows[(2*i+1)*stride+j]=grid(col[j].y);
        }
    }
    Wide up=(fmax+U-1)/U+8*d;
    int r=-4;
    while (r<=10 && up*1024*d*k>(Wide(1)<<(53+2*r))) ++r;
    require(r<=10,"anchor residual");
    Wide H=Wide(1)<<(60+2*r);
    require(Wide(4096)*k*m<=H,"coarse grid");
    Wide err=gram(rows,k,m,H);
    std::cout<<d<<','<<k<<','<<natural(up)<<','<<r<<','<<natural(err)<<'\n'<<std::flush;
}
} // namespace

int main() {
    int d=0,k=0;
    std::size_t records=0;
    try {
        std::string line;
        while (std::getline(std::cin,line)) {
            std::istringstream in(line);
            d=0;
            require(bool(in>>d>>k),"bad record header");
            verify(in,d,k);
            ++records;
        }
        require(std::cin.eof() && !std::cin.bad() && records!=0,"empty or unreadable stream");
    } catch (const std::exception &e) {
        std::cerr<<"FAILED after "<<records<<" records, d="<<d<<" ("<<e.what()<<")\n";
        return 1;
    }
}
