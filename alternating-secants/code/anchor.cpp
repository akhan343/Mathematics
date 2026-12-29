// Deterministic cubic mixed trace test generation, format -5, degree 3.
#define TR31_LIBRARY
#include "discover.cpp"
#include <array>
#include <string>

using Counts = std::array<int,2>;  // full, partial

static bool anchor(const std::string &name,int n,Vec blocks,
                   std::vector<Counts> counts,int order,int seed) {
    Stream rng{uint64_t(seed)};
    Table rows,frames;
    Vec tags,kinds,cols,tmp;
    subsets(n,3,0,tmp,rows,blocks);
    if(int(rows.size())!=order)throw runtime_error("row count mismatch");
    for(int t=0;t<(int)counts.size();t++)for(int q=0;q<2;q++)
    for(int j=0;j<counts[t][q];j++){
        int z=int(frames.size());
        int left=t?accumulate(blocks.begin(),blocks.begin()+t-1,0):0;
        int right=left+(t?blocks[t-1]:0);
        Vec x(3*n);int u=0;
        for(int i=0;i<n;i++){
            bool tag=left<=i && i<right;
            int pivot=(!tag&&u<3)?u++:-1;
            for(int l=0;l<3;l++){
                if(!tag){
                    if(pivot<0 || (q&&pivot==2&&l<2)) x[3*i+l]=rng.next();
                    else x[3*i+l]=int(l==pivot);
                }
                if(q&&l!=2)continue;
                if(t&&!tag)continue;
                if(!t && pivot>=0 && !(l==2&&pivot==2))continue;
                cols.push_back((3*z+l)*n+i);
            }
        }
        if(u!=3)throw runtime_error("not enough pivots");
        frames.push_back(x); tags.push_back(t); kinds.push_back(q);
    }
    if((int)cols.size()!=order)throw runtime_error("column count mismatch");
    Vec lookup(frames.size()*3*n,-1);
    for(int j=0;j<order;j++) lookup[cols[j]]=j;
    vector<float> mat(order*order);
    for(int i=0;i<order;i++)for(int z=0;z<(int)frames.size();z++)
    for(int u=0;u<3;u++)for(int l=0;l<3;l++){
        int j=lookup[(3*z+l)*n+rows[i][u]];
        if(j<0)continue;
        auto f=[&](int a,int b){return frames[z][3*rows[i][(u+a)%3]+(l+b)%3];};
        mat[i*order+j]=mod(f(1,1)*f(2,2)-f(1,2)*f(2,1));
    }
    auto result=selectMinor(mat,order,order,cols);
    printf("%s n=%d order=%d rank=%zu det=%d seed=%d\n",
        name.c_str(),n,order,result.rows.size(),result.det,seed);
    if((int)result.rows.size()!=order)return false;
    std::string path="certificates/anchor/"+name+".txt";
    FILE *f=fopen(path.c_str(),"w");if(!f)throw runtime_error("output");
    fprintf(f,"-5 3 %d %zu %d %d %d 0 %d %d\n",n,frames.size(),blocks[0],blocks[1],
        blocks[2],order,result.det);
    for(int j=0;j<(int)frames.size();j++){
        fprintf(f,"%d %d ",tags[j],kinds[j]);show(f,frames[j]);
    }
    show(f,result.rows);show(f,result.cols);fclose(f);
    return true;
}

int main() {
    auto run=[](const std::string &name,int n,Vec blocks,std::vector<Counts> counts,int m) {
        for(int seed=42;seed<50;seed++)if(anchor(name,n,blocks,counts,m,seed))return;
        throw runtime_error("no witness for "+name);
    };
    run("one",10,{9,0,0},{{4,4},{0,0}},120);
    run("a",5,{0,0,0},{{1,1}},10);
    run("b",14,{9,0,0},{{9,1},{1,1}},354);
    for(int m=0;m<2;m++)for(int a=0;a<2;a++)
        run(std::string("c")+std::to_string(m)+(a?"a":"s"),18+m,{9,9,0},
          {{9,0},{m+4-2*a,1},{m+4+2*a,1}},81*(m+8));
    run("dA",20,{9,9,2},{{0,0},{4,0},{0,0},{9,0}},162);
    run("dB",20,{9,9,2},{{0,0},{0,0},{4,0},{9,0}},162);
}
