// Exploratory paths to small data. No root is accepted by this code.
#define METHOD 6
#include "schur.cpp"

extern "C" void inward(int n, int threads, const M* roots, const M* input,
                       M* output, int* cost, int steps, int cap) {
    std::atomic<int> index{0};
    std::vector<std::thread> jobs;
    for (int j=0;j<threads;++j) jobs.emplace_back([&]{
        for (;;) {
            int k=index++;
            if (k>=n) break;
            State y{roots[k],*input};
            M a=*input;
            for (int d=0;d<steps;++d) {
                M b=axpy(M{},0.5,a);
                int work=0;
                bool ok=leg(y,a,b,work,cap);
                int pos=d*n+k;
                cost[pos]=ok ? work : -work;
                if (!ok) break;
                output[pos]=y.x;
                a=b;
            }
        }
    });
    for (auto& w:jobs) w.join();
}
