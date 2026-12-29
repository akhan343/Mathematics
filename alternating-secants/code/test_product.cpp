// Compare the verifier's product against entrywise 64-bit arithmetic.
// Compile with the same options as verify.cpp. This also exercises
// padded rightmost tiles, nontrivial strides and the maximum legal sum.
#define TR31_VERIFY_NO_MAIN
#include "verify.cpp"

int main() {
    int count = 0;
    for (int r : {1,3,4,7,8,9,23,256,259})
        for (int c : {1,2,3,4,5,6,7,8,16,31,255,256,257})
            for (bool add : {false,true})
                for (bool dense : {false,true}) {
                    const int as = width, bs = c+2, cs = c+5;
                    vector<Cell> a(r*as), b(width*bs), z(r*cs);
                    for (int i = 0; i < r*as; ++i)
                        a[i] = dense ? 250 : (17*i + (i%7)*19) % q;
                    for (int i = 0; i < width*bs; ++i)
                        b[i] = dense ? 250 : (i*83 + i/13) % q;
                    for (int i = 0; i < r*cs; ++i)
                        z[i] = dense ? 250 : (i*123 + 8) % q;
                    auto original = z;
                    product(r,c,width,a.data(),b.data(),bs,z.data(),cs,add);
                    for (int i = 0; i < r; ++i) {
                        for (int j = 0; j < c; ++j) {
                            u64 s = add ? u64(original[i*cs+j]) : 0;
                            for (int t = 0; t < width; ++t)
                                s += u64(a[i*as+t])*u64(b[t*bs+j]);
                            check(z[i*cs+j] == Cell(s%q), "product mismatch");
                        }
                        for (int j = c; j < cs; ++j)
                            check(z[i*cs+j] == original[i*cs+j], "overflow into stride");
                    }
                    ++count;
                }
    std::cout << count << " matrix products agree with scalar arithmetic\n";
}
