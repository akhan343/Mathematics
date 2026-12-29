// Optional cubic cells. Read fixed integer frames and candidate columns
// from stdin, then emit selected row/column indices and determinant.
// Independently checked by verify.cpp on the ordinary certificate format.
#define TR31_LIBRARY
#include "discover.cpp"
#include <iostream>

int main() {
    int n, a, b, count, c;
    if (!(cin >> n >> a >> b >> count >> c)
        || n < 6 || n > 56 || a < 1 || b < 0 || a+b > n
        || count < 1 || count > 250 || c < 1 || c > 12000)
        throw runtime_error("cell size");
    Vec h{a,b,0}, cols(c), tmp;
    Table sets, frames(count, Vec(n*3));
    subsets(n,3,0,tmp,sets,h);
    for (auto& x : frames)
        for (int& v : x)
            if (!(cin >> v) || v<0 || v>=P) throw runtime_error("entry");
    Vec lookup(n*3*count,-1);
    for (int i=0;i<c;i++) {
        int& v=cols[i];
        if (!(cin >> v) || v<0 || v>=int(lookup.size()) || lookup[v]!=-1)
            throw runtime_error("column");
        lookup[v]=i;
    }
    int r=int(sets.size());
    vector<float> mat(size_t(r)*c);
    for (int i=0;i<r;i++)
        for (int z=0;z<count;z++)
            for (int u=0;u<3;u++)
                for (int j=0;j<3;j++) {
                    int col=lookup[(z*3+j)*n+sets[i][u]];
                    if (col<0) continue;
                    // Cyclic indexing incorporates the cofactor sign.
                    auto at = [&](int v,int k) {
                        return frames[z][3*sets[i][(u+v)%3]+(j+k)%3];
                    };
                    mat[i*c+col]=mod(at(1,1)*at(2,2)-at(1,2)*at(2,1));
                }
    auto answer=selectMinor(mat,r,c,cols);
    printf("%zu %d\n",answer.rows.size(),answer.det);
    show(stdout,answer.rows);
    show(stdout,answer.cols);
}
