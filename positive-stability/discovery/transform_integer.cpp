// Integer reconstruction for the Cayley-transform test.
// clang++ -std=c++17 -O3 discovery/transform_integer.cpp -o /tmp/ti && /tmp/ti
//
// The nine fixed ratios are guided by the optimized example in
// logs/transform.txt. We balanced the matrix by diagonal similarity and
// scaled by the maximum absolute entry. Starting at this matrix, SLSQP
// maximized a common degree-normalized margin, using t as a variable.
// Approximate symmetry under signed transposition suggested the nine
// entries below. Every step of the following local search around that
// template uses integer arithmetic. No optimality is claimed.
//
// The trial entries have absolute value at most 42, t at most 34.
// Matrix products and the mixed matrix have entries of absolute value
// at most 4*42^2 + 34^2 + 2*34*42 = 11068. Thus all determinant
// calculations fit in signed 64-bit integers (24*11068^4 < 2^63).
#include <cstdint>
#include <iostream>

using Z = std::int64_t;

struct Matrix {
    Z a[4][4];
    Z d2(int i,int j,int u,int v) const {
        return a[i][u]*a[j][v]-a[i][v]*a[j][u];
    }
    Z d3(int i,int j,int k,int x,int y,int z) const {
        return a[i][x]*d2(j,k,y,z)-a[i][y]*d2(j,k,x,z)+a[i][z]*d2(j,k,x,y);
    }
    Z det() const {
        return a[0][0]*d3(1,2,3,1,2,3)-a[0][1]*d3(1,2,3,0,2,3)
             + a[0][2]*d3(1,2,3,0,1,3)-a[0][3]*d3(1,2,3,0,1,2);
    }
    bool good() const {
        for (int i=0; i<4; i++) if (a[i][i]<=0) return false;
        for (int i=0; i<4; i++) for (int j=i+1; j<4; j++)
            if (d2(i,j,i,j)<=0) return false;
        for (int i=0; i<4; i++) for (int j=i+1; j<4; j++) for (int k=j+1; k<4; k++)
            if (d3(i,j,k,i,j,k)<=0) return false;
        return det()>0;
    }
    Matrix square() const {
        Matrix B={};
        for (int i=0; i<4; i++) for (int j=0; j<4; j++) for (int k=0; k<4; k++)
            B.a[i][j]+=a[i][k]*a[k][j];
        return B;
    }
};

Z y[9], base[9];

bool search(int n,int j) {
    if (j<9) {
        for (Z i=base[j]-1; i<=base[j]+2; i++) {
            y[j]=i;
            if (search(n,j+1)) return true;
        }
        return false;
    }
    Z a=y[0], b=y[1], c=y[2], d=y[3], e=y[4], f=y[5], g=y[6], h=y[7], i=y[8];
    Matrix A = {a,b,c,-d, -c,e,f,-g, -b,-h,e,i, -d,-i,g,n};
    if (!A.good()) return false;
    Matrix B=A.square();
    if (!B.good()) return false;
    for (int t=1; t<=n; t++) {
        Matrix C=B;
        for (int k=0; k<4; k++) {
            C.a[k][k]+=t*t;
            C.a[3][k]+=2*t*A.a[3][k];
        }
        if (C.det()>=0) continue;
        std::cout << "t = " << t << ", mixed determinant = " << C.det() << "\n";
        for (auto &r : A.a)
            std::cout << r[0] << " " << r[1] << " " << r[2] << " " << r[3] << "\n";
        return true;
    }
    return false;
}

int main() {
    // Conjugate the template by diag(1,r/50,50/r,1) before rounding.
    const Z ratios[9]={140585,45886,239090,94260,121886,456178,231920,246065,493706};
    const int powers[9]={0,-1,1,0,0,2,1,-2,-1};
    for (int n=3; n<=34; n++) for (int r=25; r<=80; r++) {
        for (int j=0; j<9; j++) {
            Z u=n*ratios[j], v=1000000;
            for (int k=0; k<powers[j]; k++) {u*=r; v*=50;}
            for (int k=0; k>powers[j]; k--) {u*=50; v*=r;}
            base[j]=u/v;
        }
        if (search(n,0)) return 0;
    }
    return 1;
}
