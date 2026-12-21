// Two legs from a permuted diagonal through a complex waypoint.
// Used only for discovering candidate centers, independently certified later.
#define METHOD 6
#include "schur.cpp"

extern "C" void cross_diag(int n, int threads, M *xs, const M *d,
                           const M *ab, int *cost, int cap) {
    std::atomic<int> next{0};
    std::vector<std::thread> jobs;
    for (int j=0; j<threads; ++j) jobs.emplace_back([&] {
        for (;;) {
            const int k = next++;
            if (k>=n) break;
            State y{xs[k], ab[2*k]};
            int work=0;
            const bool ok = leg(y,ab[2*k],ab[2*k+1],work,cap)
                         && leg(y,ab[2*k+1],*d,work,cap);
            if (ok) xs[k]=y.x;
            cost[k]=ok ? work : -work;
        }
    });
    for (auto &job:jobs) job.join();
}
