// Return to full data starting from an approximate bounded limit.
#define METHOD 6
#include "schur.cpp"
static int leave(M& x, const M& u, int power, int cap, C bend) {
    int work=0;
    State y{x,u};
    auto point = [&](double t) {
        M v{};
        for(int i=0;i<8;i++) for(int j=0;j<8;j++)
            v[i][j]=u[i][j]*(t*(C(1)+bend*(1-t)));
        return v;
    };
    double t=std::ldexp(1.0,-power);
    M v=point(t);
    double rel=0;
    for (int i=0;i<10;i++) {
        work++;
        if(!move(y,v,false,rel)) return -work;
        if(rel<1.e-18) break;
    }
    if(!(rel<1.e-12)) return -work;
    while (t<1.0) {
        M w=point(2*t);
        if(!leg(y,v,w,work,cap))return -work;
        v=w;
        t*=2;
    }
    x=y.x;
    return work;
}
extern "C" void outward(int n, int jobs, M* x,const M* u, int* cost,
                        int power, int cap, double bend) {
    std::atomic<int> index{0};
    std::vector<std::thread> workers;
    for(int i=0;i<jobs;++i)workers.emplace_back([&]{
        while(true) {
            const int k=index++;
            if(k>=n)break;
            cost[k]=leave(x[k],*u,power,cap,C(0,bend));
        }
    });
    for(auto& w:workers)w.join();
}
