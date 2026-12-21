// Explore U(t)=D+t(U-D), with D diagonal. No root certificates.
#define METHOD 6
#include "schur.cpp"

extern "C" void line(int n, int threads, const M* roots, const M* input, const M* target,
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
                double h=(d+1==steps ? 0 : std::ldexp(1.0,-d-1));
                M b=axpy(*target,h,*input-*target);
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
