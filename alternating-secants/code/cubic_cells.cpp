// Generate cubic interpolation cells. The Lean checker independently reads
// the emitted frames and selected indices. Counts follow TR31.CubeAnchor.Cell.
// c++ -O3 -std=c++17 code/cubic_cells.cpp -o build/cubic-cells
// build/cubic-cells build/cc < jobs.txt
#define TR31_LIBRARY
#include "discover.cpp"
#include <array>
#include <filesystem>
#include <iostream>
#include <sstream>
#include <string>

namespace fs = std::filesystem;
using Job = std::array<int, 13>;
static const int tag_id[] = {0,0,1,1,1,2,2,3,3};
static const int kind_id[] = {0,2,0,1,3,0,2,0,2};

static bool emit(const Job& job, const fs::path& path, int seed) {
    const auto [k,r,h,z,f,u,a,b,c,d,e,v,w] = job;
    const int n = k+r+h+z;
    Vec widths{k,r,h};
    Table rows, frames;
    Vec cols, tags, kinds, tmp;
    subsets(n,3,0,tmp,rows,widths);
    Stream stream{uint64_t(seed)};
    Vec block(n);
    for (int t=0,left=0;t<3;t++) {
        for (int i=0;i<widths[t];i++) block[left++]=t+1;
    }
    for (int group=0;group<9;group++) {
        int tag=tag_id[group], kind=kind_id[group];
        int carrier=kind<2?0:kind-1;
        for (int j=0;j<job[group+4];j++) {
            int idx=int(frames.size());
            Vec piv;
            for (int i=0;i<n;i++)
                if ((!tag||block[i]!=tag) && (!carrier||block[i]!=carrier))
                    piv.push_back(i);
            if (carrier) {
                for (int i=0;i<n;i++) if (block[i]==carrier) piv.push_back(i);
            }
            if (piv.size()<3) throw runtime_error("insufficient chart coordinates");
            if (carrier) {
                for (int i=0;i<n;i++) if (block[i]==carrier) {piv[2]=i; break;}
            }
            Vec frame(3*n);
            for (int i=0;i<n;i++) {
                bool tagged=tag&&block[i]==tag;
                bool chart=i==piv[0]||i==piv[1]||i==piv[2];
                for (int slot=0;slot<3;slot++) {
                    if (!tagged && !(carrier&&slot!=2&&block[i]==carrier))
                        frame[3*i+slot]=chart?int(i==piv[slot]):stream.next();
                    bool use;
                    if (tag) use=tagged&&(!carrier||slot<2)&&(kind!=1||slot==2);
                    else if (carrier) use=(slot==2&&block[i]==carrier)||(slot<2&&!chart);
                    else use=!chart||(i==piv[0]&&slot==0);
                    if (use) cols.push_back((idx*3+slot)*n+i);
                }
            }
            frames.push_back(frame);
            tags.push_back(tag);
            kinds.push_back(kind);
        }
    }
    Vec lookup(frames.size()*3*n,-1);
    int R=int(rows.size()), C=int(cols.size());
    if (min(R,C)<1 || int64_t(R)*C>100000000)
        throw runtime_error("unsupported matrix size");
    if (C != (3*n-8)*f+(2*n+k-6)*u+k*(3*a+b+2*c)+r*(3*d+2*e)+h*(3*v+2*w))
        throw runtime_error("unexpected column count");
    for (int i=0;i<C;i++) lookup[cols[i]]=i;
    vector<float> mat(size_t(R)*C);
    for (int i=0;i<R;i++)
        for (int l=0;l<int(frames.size());l++)
            for (int b0=0;b0<3;b0++)
                for (int j=0;j<3;j++) {
                    int col=lookup[(l*3+j)*n+rows[i][b0]];
                    if (col<0) continue;
                    auto at=[&](int offset,int s) {
                        return frames[l][3*rows[i][(b0+offset)%3]+(j+s)%3];
                    };
                    mat[i*C+col]=mod(at(1,1)*at(2,2)-at(1,2)*at(2,1));
                }
    auto out=selectMinor(mat,R,C,cols);
    if (int(out.rows.size())!=min(R,C)) return false;
    FILE* file=fopen(path.string().c_str(),"w");
    if (!file) throw runtime_error("cannot open output");
    fprintf(file,"-5 3 %d %zu %d %d %d 0 %zu %d\n",n,frames.size(),k,r,h,
            out.rows.size(),out.det);
    for (int i=0;i<int(frames.size());i++) {
        fprintf(file,"%d %d ",tags[i],kinds[i]);
        show(file,frames[i]);
    }
    show(file,out.rows);
    show(file,out.cols);
    if (fclose(file)) throw runtime_error("output write error");
    std::cout<<path.string()<<" rows="<<R<<" cols="<<C<<" order="<<out.rows.size()
             <<" seed="<<seed<<" det="<<out.det<<std::endl;
    return true;
}

static void generate(const fs::path& out, const Job& job) {
    std::string name="cc";
    for (int x : job) {
        if (x<0||x>255) throw runtime_error("parameter out of bounds");
        name+="-"+std::to_string(x);
    }
    if (accumulate(job.begin(),job.begin()+4,0)>128 ||
        accumulate(job.begin()+4,job.end(),0)>255)
        throw runtime_error("unsupported dimensions");
    if ((!job[0]&&(job[1]||job[2]))||(!job[1]&&job[2]))
        throw runtime_error("blocks must form a prefix");
    for (int seed=1;seed<=12;seed++)
        if (emit(job,out/(name+".txt"),seed)) return;
    throw runtime_error("no full minor for "+name);
}

int main(int argc, char** argv) {
    if (argc!=2&&argc!=15) {
        std::cerr<<"usage: cubic-cells OUTDIR [k r h z f u a b c d e v w]\n";
        return 2;
    }
    try {
        fs::path out=argv[1];
        fs::create_directories(out);
        Job job{};
        if (argc==15) {
            for (int i=0;i<13;i++) job[i]=std::stoi(argv[2+i]);
            generate(out,job);
        } else {
            std::string line;
            while (std::getline(std::cin,line)) {
                std::istringstream input(line);
                input>>std::ws;
                if (input.eof()||input.peek()=='#') continue;
                for (int& x:job) if (!(input>>x)) throw runtime_error("bad job");
                input>>std::ws;
                if (!input.eof()) throw runtime_error("extra arguments");
                generate(out,job);
            }
        }
    } catch (const std::exception& err) {
        std::cerr<<err.what()<<"\n";
        return 1;
    }
}
