// Finite integer boxes only. No floating-point spectral tests.
// |det| including all Leibniz partial sums <= n! (n B^2)^n < 2^63.
#include <array>
#include <chrono>
#include <iostream>
#include <vector>
#include <algorithm>
using Z=long long;
using Row=std::array<Z,6>;
using Mat=std::array<Row,6>;
int n,limit;
Z visited,unstable,first,both;
std::vector<int> reps;
Z det(const Mat& a,int rows,int cols){
    if(!rows) return 1;
    int r=__builtin_ctz(rows);
    Z sum=0,sign=1;
    for(int j=cols;j;j&=j-1){
        int c=__builtin_ctz(j);
        sum+=sign*a[r][c]*det(a,rows^(1<<r),cols^(1<<c));
        sign=-sign;
    }
    return sum;
}
bool positive(const Mat& a){
    for(int s:reps) if(det(a,s,s)<=0) return false;
    return true;
}
bool bad(const Row& a){
    if(n==5){
        Z p=a[1]+a[4], q=a[2]+a[3], u=4*a[0]-p-q;
        // four times the two modal real parts = u +/- sqrt(5)(p-q)
        return a[0]+p+q<=0 || u<=0 || u*u<=5*(p-q)*(p-q);
    }
    // Antiperiodic modes at pi/6, pi/2 and 5pi/6 and conjugates.
    Z p=a[1]-a[5],q=a[2]-a[4],u=2*a[0]+q;
    return a[0]-q<=0 || u<=0 || u*u<=3*p*p;
}
void enumerate(Row& a,int k){
    if(k<n){
        for(a[k]=(k? -limit:1);a[k]<=limit;a[k]++) enumerate(a,k+1);
        return;
    }
    ++visited;
    if(!bad(a))return;
    ++unstable;
    Mat A={},C={};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        A[i][j]=a[(j+n-i)%n]*((n==6 && j<i)?-1:1);
    if(!positive(A))return;
    ++first;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int l=0;l<n;l++)
        C[i][j]+=A[i][l]*A[l][j];
    if(!positive(C))return;
    ++both;
    for(int j=0;j<n;j++)std::cout<<a[j]<<" ";
    std::cout<<"candidate\n";
}
int main(){
    for(n=5;n<=6;n++){
        auto start=std::chrono::steady_clock::now();
        limit=n==5?12:6;
        reps.clear();
        // Both powers commute with the signed shift. Cycling indices
        // changes a principal matrix by simultaneous signed permutation.
        for(int s=1;s<(1<<n);s++){
            int r=s,m=s;
            for(int h=0;h<n;h++){
                r=((r*2)&((1<<n)-1))|(r>>(n-1));
                m=std::min(r,m);
            }
            if(s==m)reps.push_back(s);
        }
        Row a={};
        visited=unstable=first=both=0;
        enumerate(a,0);
        std::cout<<"order "<<n<<" bound "<<limit<<" masks "<<reps.size()
          <<" visited "<<visited<<" nonstable "<<unstable<<" also P "<<first
          <<" also P2 "<<both<<" seconds "
          <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
    }
}
