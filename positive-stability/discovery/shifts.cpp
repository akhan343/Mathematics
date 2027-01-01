// Find P² matrices for which a scalar shift loses the square condition.
// Build with c++ -O3 -std=c++17 discovery/shifts.cpp -o /tmp/shifts
// All arithmetic in the test is integral. For these parameter ranges,
// |A_ij| <= 152 and direct bounds on each row give |(A²)_ij| < 9000.
// Even 24 * 9000^4 and the scaled quartic fit in signed 64 bits.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <random>

using Integer = long long;
using Matrix = std::array<std::array<Integer, 4>, 4>;

Integer minor2(const Matrix& a, int i, int j, int x, int y) {
    return a[i][x] * a[j][y] - a[i][y] * a[j][x];
}

Integer minor3(const Matrix& a, int i, int j, int k, int x, int y, int z) {
    return a[i][x] * minor2(a, j, k, y, z)
         - a[i][y] * minor2(a, j, k, x, z)
         + a[i][z] * minor2(a, j, k, x, y);
}

Integer determinant(const Matrix& a) {
    return a[0][0] * minor3(a, 1, 2, 3, 1, 2, 3)
         - a[0][1] * minor3(a, 1, 2, 3, 0, 2, 3)
         + a[0][2] * minor3(a, 1, 2, 3, 0, 1, 3)
         - a[0][3] * minor3(a, 1, 2, 3, 0, 1, 2);
}

bool isP(const Matrix& a) {
    for (int i = 0; i < 4; ++i) {
        if (a[i][i] <= 0) return false;
        for (int j = 0; j < i; ++j) {
            if (minor2(a, i, j, i, j) <= 0) return false;
            for (int k = 0; k < j; ++k)
                if (minor3(a, i, j, k, i, j, k) <= 0) return false;
        }
    }
    return determinant(a) > 0;
}

Matrix square(const Matrix& a) {
    Matrix b{};
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            for (int k = 0; k < 4; ++k)
                b[i][j] += a[i][k] * a[k][j];
    return b;
}

// The trailing block has unit diagonal and (A²)_32 = j*f - 2*k
// in zero-based coordinates. Target a small value of that entry.
// This shape was suggested by a continuous search for a negative pair.
Matrix sample(std::mt19937& gen, int m) {
    // Keep the stream positions of the discovery run, which also drew
    // a discarded dense initialization at every trial.
    gen.discard(20);
    auto draw = [&](int upper) { return int(gen() % (upper + 1)); };
    int c = 1 + draw(m / 2);
    int k = 1 + draw(m / 2);
    int h = 1 + draw(m / 2);
    int f = 1 + draw(m / 2);
    int g = draw(m / 2);
    int j = std::max(1, (2 * k + draw(2) - 1) / f);
    int i = draw(j * g / c);
    Matrix a;
    a[0] = {1 + draw(3 * m), draw(2 * m), 0, c};
    a[1] = {draw(2 * m), 1 + draw(2 * m), f, g};
    a[2] = {-h, 0, 1, 0};
    a[3] = {-i, j, -k, 1};
    return a;
}

int main() {
    std::mt19937 gen(10023);
    Integer best = 10000;
    std::cout << "seed 10023, 10000000 trials per m, indices and trial numbers start at 0\n";
    std::cout << "record m trial i j denominator scaled_minor cross_coefficient score\n";
    for (int m : {3, 4, 5, 6, 8, 12, 16}) {
        for (int trial = 0; trial < 10000000; ++trial) {
            const Matrix a = sample(gen, m);
            if (!isP(a)) continue;
            const Matrix b = square(a);
            if (!isP(b)) continue;
            for (int i = 1; i < 4; ++i) for (int j = 0; j < i; ++j) {
                // det((A²+tA)[i,j]) = v + cross*t + u*t².
                const Integer cross = a[i][i] * b[j][j] + a[j][j] * b[i][i]
                                    - a[i][j] * b[j][i] - a[j][i] * b[i][j];
                if (cross >= 0) continue;
                const Integer v = minor2(b, i, j, i, j);
                const Integer u = minor2(a, i, j, i, j);
                const Integer c = b[i][i] + b[j][j] + 4 * u;
                for (Integer d = 1; d <= 16; ++d) {
                    // d^4 times the corresponding minor of (A + I/d)².
                    const Integer value = 1 + 2*d*(a[i][i] + a[j][j])
                                        + c*d*d + 2*cross*d*d*d + v*d*d*d*d;
                    if (value >= 0) continue;
                    Integer score = 10 * d;
                    for (const auto& row : a)
                        for (auto x : row) score += std::abs(x) + 2 * (x != 0);
                    if (score >= best) continue;
                    best = score;
                    std::cout << "found " << m << ' ' << trial << ' ' << i << ' ' << j
                              << ' ' << d << ' ' << value << ' ' << cross << ' ' << best << '\n';
                    for (const auto& row : a)
                        std::cout << row[0] << ' ' << row[1] << ' ' << row[2] << ' ' << row[3] << '\n';
                }
            }
        }
        std::cout << "tried " << m << '\n';
    }
}
