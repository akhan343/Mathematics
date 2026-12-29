// Discover the ten exceptional cases used by projection.py.
// Work with diagonals |i-j| before reversing columns. Output a witness
// once sum_h max(0, length_h - 4) >= 2 popcount(s) - 1. The two
// remaining mask bits only add cells without raising the target.
// Build with c++ -O3 -std=c++17 code/permutation_search.cpp -o build/perms
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <vector>

using Perm = std::array<int, 7>;

int main() {
    Perm a{0, 1, 2, 3, 4, 5, 6};
    std::vector<Perm> perms;
    do { perms.push_back(a); } while (std::next_permutation(a.begin(), a.end()));
    for (int s = 1; s < 32; ++s) {
        const int k = 2 * static_cast<int>(std::bitset<5>(s).count()) - 1;
        int best = -1;
        Perm A{}, B{};
        int allowed[7][7];
        for (int i = 0; i < 7; ++i)
            for (int j = 0; j < 7; ++j)
                allowed[i][j] = (s >> std::abs(i - j)) & 1;
        for (const auto &p : perms) {
            for (const auto &q : perms) {
                int tot = 0;
                for (int h = -2; h <= 2; ++h) {
                    int count = 0;
                    for (int i = std::max(0, -h); i < std::min(7, 7 - h); ++i)
                        count += allowed[p[i]][q[i + h]];
                    tot += std::max(0, count - 4);
                }
                if (tot > best) { best = tot; A = p; B = q; }
                if (best >= k) break;
            }
            if (best >= k) break;
        }
        if (best < k) return 1;
        if (A == perms[0] && B == perms[0]) continue;
        std::cout << s << " ";
        for (auto v : A) std::cout << v;
        std::cout << " ";
        for (auto v : B) std::cout << v;
        std::cout << "\n";
    }
}
