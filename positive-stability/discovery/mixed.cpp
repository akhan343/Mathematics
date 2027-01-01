// Search order-three matrices with a prescribed sign pattern.
// clang++ -std=c++17 -O3 discovery/mixed.cpp -o /tmp/mixed && /tmp/mixed
//
// The sign pattern came from a real-valued L-BFGS-B search. This independent
// enumeration uses only exact signed 64-bit integer arithmetic and stops on
// its first hit. We require 1 <= z <= y <= x <= 20, all off-diagonal
// magnitudes in [1,x], and t=k/2 in [1/2,x). No minimality is claimed.
//
//             [  x  -a  -b ]
//         A = [ -c   y  -d ]
//             [ -e   f   z ]
//
// Entry magnitudes of A^2 are at most 1200, principal 2-minors at most
// 2,880,000, and det(A) at most 48,000 in absolute value. For k < 40 the
// scaled polynomial below and all its intermediate products are < 10^12
// in absolute value.
#include <cstdint>
#include <iostream>
using Int = std::int64_t;

bool search(Int x, Int y, Int z) {
    for (Int a=1; a<=x; ++a)
    for (Int c=1; c<=x && a*c<x*y; ++c)
    for (Int b=1; b<=x; ++b)
    for (Int e=1; e<=x && b*e<x*z; ++e)
    for (Int d=1; d<=x; ++d)
    for (Int f=1; f<=x && d*f<y*y+a*c && d*f<z*z+b*e; ++f) {
        const Int F = y*z+d*f;
        const Int C = x*F-a*c*z-b*e*y-a*d*e+b*c*f;
        if (C<=0) continue;
        const Int B = F+x*y-a*c+x*z-b*e;
        const Int M = B*(y+z)-(x+y+z)*F-C;
        // The sum x*t^4 + M*t^2 + C*F must be negative.
        if (M>=0 || M*M<=4*x*F*C) continue;
        const Int v = x*x+a*c+b*e, w = y*y+a*c-d*f, u = z*z+b*e-d*f;
        if (v*w-(-a*(x+y)-b*f)*(-c*(x+y)+d*e)<=0) continue;
        if (v*u-(-b*(x+z)+a*d)*(-e*(x+z)-c*f)<=0) continue;
        const Int r = w*u-(b*c-d*(y+z))*(a*e+f*(y+z));
        if (r<=0) continue;
        for (Int k=1; k<2*x; ++k) {
            // 32 times det of A^2+t^2 I with row 0 taken from A+t I.
            const Int q = (k+2*x)*k*k*k*k + 4*(u+w)*k*k*k
                        + 8*M*k*k + 16*r*k + 32*C*F;
            if (q>=0) continue;
            std::cout << x << " " << -a << " " << -b << "\n"
                      << -c << " " << y << " " << -d << "\n"
                      << -e << " " << f << " " << z << "\n"
                      << "t = " << k << "/2, determinant = " << q << "/32\n";
            return true;
        }
    }
    return false;
}

int main() {
    for (Int x=2; x<=20; ++x)
    for (Int y=1; y<=x; ++y)
    for (Int z=1; z<=y; ++z)
        if (search(x,y,z)) return 0;
    return 1;
}
