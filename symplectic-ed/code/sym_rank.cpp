// Homogeneous multiplication in reverse lexicographic order. Used by sym_rank.py.
// All matrix entries are integers, including in the blocked products below.
#ifdef NDEBUG
#error "Build with assertions enabled."
#endif
#ifdef __APPLE__
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#else
#include <cblas.h>
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Small = uint16_t;
using I = int64_t;
template<class T> using V = vector<T>;
constexpr int n = 33, p = 1009, nc = 32;
int inv[p];
int red(I x) { int r = x % p; return r < 0 ? r+p : r; }
auto startTime = chrono::steady_clock::now();
double now() { return chrono::duration<double>(chrono::steady_clock::now()-startTime).count(); }
struct Matrix {
  int m, w;
  V<Small> data;
  Matrix(int a=0,int b=0):m(a), w(b), data(size_t(a)*b) {}
  Small *operator[](int i) { return data.data()+size_t(i)*w; }
  Small const *operator[](int i) const { return data.data()+size_t(i)*w; }
};
// Perform C = A*B. The entries have absolute value at most 1008.
// Every intermediate dot product is bounded by 200000 * 1008^2 < 2^53.
void mul(int m,int k,int w,const double *a,const double *b,double *c) {
  assert(k>0 && k<=200000 && m>0 && w>0);
  cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,m,w,k,
              1.0,a,k,b,w,0.0,c,w);
}
struct Profile {
  V<int> piv, free;
  // Store the normalized pivot tails. Rows below the panel are
  // updated only after the factors in the current panel are known.
  Profile(Matrix &a) {
    constexpr int h=64;
    int r=0;
    V<I> u(size_t(h)*a.m);
    V<double> factor(size_t(h)*a.m), tail(size_t(h)*a.w);
    for(int s=0;s<a.w && r<a.m;s+=h) {
      int t=min(a.w,s+h), width=t-s, base=r;
      bool nonzero=false;
      for(int i=base;i<a.m;i++){
        auto x=&u[size_t(i)*h];
        for(int j=0;j<width;j++){
          x[j]=a[i][s+j]; nonzero |= x[j]!=0;
        }
      }
      if(!nonzero) continue;
      int stride=min(h,a.m-r);
      for(int j=0;j<width && r<a.m;j++) {
        int q=r;
        while(q<a.m && red(u[size_t(q)*h+j])==0) q++;
        if(q==a.m)continue;
        if(q!=r) {
          swap_ranges(&u[size_t(q)*h],&u[size_t(q)*h]+width,&u[size_t(r)*h]);
          swap_ranges(a[q]+s,a[q]+a.w,a[r]+s);
          swap_ranges(&factor[size_t(q)*stride],&factor[size_t(q)*stride]+r-base,
                      &factor[size_t(r)*stride]);
        }
        auto v=&u[size_t(r)*h];
        int scale=inv[red(v[j])];
        for(int l=j;l<width;l++) v[l]=red(v[l]*scale);
        for(int l=0;l<width;l++) a[r][s+l]=red(v[l]);
        V<I> work(a[r]+t,a[r]+a.w);
        for(int ii=base;ii<r;ii++) {
          I z=factor[size_t(r)*stride+ii-base];
          if(z)for(int k=t;k<a.w;k++)work[k-t]+=z*a[ii][k];
        }
        for(int k=t;k<a.w;k++)a[r][k]=red(work[k-t]*scale);
        piv.push_back(s+j);
        for(int i=r+1;i<a.m;i++) {
          auto x=&u[size_t(i)*h];
          I z=red(-x[j]);
          factor[size_t(i)*stride+r-base]=z;
          if(z)for(int l=j+1;l<width;l++)x[l]+=z*v[l];
        }
        r++;
      }
      int k=r-base, w=a.w-t;
      if(!w || !k || r==a.m)continue;
      for(int l=0;l<k;l++)
        copy(a[base+l]+t,a[base+l]+a.w,tail.data()+size_t(l)*w);
      V<double> tmp(size_t(512)*w), pack(size_t(512)*k);
      for(int i=r;i<a.m;i+=512){
        int m=min(a.m-i,512);
        for(int l=0;l<m;l++)copy_n(&factor[size_t(i+l)*stride],k,pack.data()+l*k);
        mul(m,k,w,pack.data(),tail.data(),tmp.data());
        for(int l=0;l<m;l++) {
          auto ptr=a[i+l]+t;
          auto v=tmp.data()+size_t(l)*w;
          for(int j=0;j<w;j++)ptr[j]=red(ptr[j]+I(v[j]));
        }
      }
    }
    for(int j=0;j<a.w;j++)
      if(!binary_search(piv.begin(),piv.end(),j))free.push_back(j);
  }
  Matrix back(Matrix const &a) const {
    Matrix out(a.w,free.size());
    for(int i=0;i<out.w;i++)out[free[i]][i]=1;
    int w=out.w;
    constexpr int panel=96;
    for(int end=piv.size();end>0;end-=panel) {
      int begin=max(0,end-panel), m=end-begin, k=piv.size()-end;
      V<double> b(size_t(m)*w);
      if(k && w){
        V<double> x(size_t(m)*k), y(size_t(k)*w);
        for(int i=0;i<m;i++)for(int j=0;j<k;j++)
          x[i*k+j]=a[begin+i][piv[end+j]];
        for(int j=0;j<k;j++)copy_n(out[piv[end+j]],w,y.data()+size_t(j)*w);
        mul(m,k,w,x.data(),y.data(),b.data());
      }
      V<I> v(w);
      for(int i=end-1;i>=begin;i--){
        for(int l=0;l<w;l++)
          v[l]=-I(b[size_t(i-begin)*w+l])-(free[l]>piv[i]?a[i][free[l]]:0);
        for(int j=i+1;j<end;j++) {
          I q=a[i][piv[j]]; if(!q)continue;
          for(int l=0;l<w;l++)v[l]-=q*out[piv[j]][l];
        }
        for(int l=0;l<w;l++)out[piv[i]][l]=red(v[l]);
      }
    }
    return out;
  }
};
struct Word {
  int c, first, rest, id;
};
struct Basis {
  V<Word> v;
  array<V<int>,nc> ids;
  void add(int c,int i,int l) {
    v.push_back({c,i,l,int(ids[c].size())});
    ids[c].push_back(int(v.size())-1);
  }
  int size() const { return v.size(); }
  int size(int c) const { return ids[c].size(); }
};
int color[n];
struct State {
  Basis pr,cu;
  array<V<V<Small>>,n> map;
  // Optional local checkpoint, generated and reloaded by the same binary.
  void save(string const &name) const {
    ofstream f(name,ios::binary);
    for(auto x:color) f.write((char*)&x,sizeof x);
    for(auto b:{&pr,&cu}){
      int count=b->size();
      f.write((char*)&count,sizeof count);
      f.write((char*)b->v.data(),sizeof(Word)*count);
    }
    for(auto &m:map)for(auto &v:m)f.write((char*)v.data(),sizeof(Small)*v.size());
    f.close(); assert(f);
  }
  void load(string const &name,bool metadata=false) {
    ifstream f(name,ios::binary);
    for(auto x:color){int y; f.read((char*)&y,sizeof y);assert(x==y);}
    for(auto b:{&pr,&cu}){
      int count; f.read((char*)&count,sizeof count); assert(f && count>0 && count<200000);
      *b=Basis();
      for(int i=0;i<count;i++){
        Word a; f.read((char*)&a,sizeof a);
        assert(f && a.c>=0 && a.c<nc && a.first>=0 && a.first<n);
        b->add(a.c,a.first,a.rest);
      }
    }
    if(metadata)return;
    for(int i=0;i<n;i++){
      map[i].resize(pr.size());
      for(int l=0;l<pr.size();l++){
        auto &v=map[i][l];
        v.resize(cu.size(color[i]^pr.v[l].c));
        f.read((char*)v.data(),sizeof(Small)*v.size()); assert(f);
      }
    }
    assert(f.peek()==EOF);
  }
  // The multiplication maps are stored by output character.
  void read() {
    int nn,N; cin>>nn>>N; assert(nn==n && N==466);
    for(int i=0;i<n;i++){
      cin>>color[i]; assert(0<=color[i] && color[i]<nc);
      pr.add(color[i],i,0);
    }
    V<int> tags(N);
    for(int &c:tags)cin>>c;
    V<V<pair<int,int>>> table(n*n);
    for(auto &r:table){
      int k; cin>>k; assert(cin && 0<=k && k<=N);
      r.resize(k);
      for(auto &[l,x]:r){cin>>l>>x; assert(cin && l>=0 && l<N && x>0 && x<p);}
    }
    // Rows and columns are in decreasing order of sorted tuples.
    int next=N-1;
    V<pair<int,int>> words(N);
    for(int i=0;i<n;i++)for(int j=i;j<n;j++){
      auto &r=table[i*n+j];
      if(r.size()==1 && r[0]==make_pair(next,1)){
        assert(tags[next]==(color[i]^color[j]));
        words[next--]={i,j};
      }
    }
    assert(next==-1);
    for(int l=0;l<N;l++)cu.add(tags[l],words[l].first,words[l].second);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
      int c=color[i]^color[j];
      V<Small> a(cu.size(c));
      for(auto [l,x]:table[i*n+j]){
        assert(tags[l]==c); a[cu.v[l].id]=x;
      }
      map[i].push_back(std::move(a));
    }
  }
};
// At a fixed output character, a slot x_i b is canonical if i<=min(b).
// Otherwise write b=x_j l with j<i, and use x_j (x_i l) instead.
// All these replacements decrease the outside index.
struct Block {
  State const &s;
  int c;
  struct Task {int i,l,dst,sgn;};
  V<Task> tasks[n];
  V<pair<int,int>> slots;
  V<int> ids[n];
  int nr=0,total=0;
  Block(State const &s,int c):s(s),c(c) {
    V<char> normal(n*s.pr.size());
    for(auto b:s.cu.v)normal[b.first*s.pr.size()+b.rest]=1;
    for(int i=n-1;i>=0;i--){
      ids[i].assign(s.cu.size(),-1);
      for(int k:s.cu.ids[color[i]^c]) {
        auto b=s.cu.v[k];
        ids[i][k]=total++;
        if(i<=b.first)slots.emplace_back(i,k);
        else tasks[b.first].push_back({i,b.rest,ids[i][k],0});
      }
    }
    // Use only the prolongations of nonstandard x_j*l, j<=min(l),
    // by variables x_i, i>j. The upper bounds need no converse.
    for(int j=n-1;j>=0;j--)for(int l=0;l<s.pr.size();l++){
      if(j>s.pr.v[l].first || normal[j*s.pr.size()+l])continue;
      for(int i=j+1;i<n;i++)if((color[i]^color[j]^s.pr.v[l].c)==c) {
        tasks[j].push_back({i,l,nr,1});
        tasks[i].push_back({j,l,nr,-1});
        nr++;
      }
    }
  }
  // Evaluate all product slots and/or their commutation differences.
  // Identity input gives the relation matrix. After elimination repeat
  // with the reduced slots to obtain the next multiplication table.
  void apply(Matrix *rows,Matrix const *basis,State *next) {
    int size=basis?basis->w:slots.size();
    constexpr int chunk=768;
    for(int off=0;off<size;off+=chunk){
      int w=min(size-off,chunk);
      Matrix val(total,w);
      for(int k=0;k<int(slots.size());k++){
        auto [i,b]=slots[k]; auto dst=val[ids[i][b]];
        if(basis) copy_n((*basis)[k]+off,w,dst);
        else if(off<=k && k<off+w)dst[k-off]=1;
      }
      for(int j=0;j<n;j++){
        V<Task> todo;
        for(auto t:tasks[j])if(!t.sgn || rows)todo.push_back(t);
        if(todo.empty())continue;
        auto &keys=s.cu.ids[color[j]^c];
        int k=keys.size(); assert(k);
        V<double> b(size_t(k)*w);
        for(int l=0;l<k;l++)
          copy_n(val[ids[j][keys[l]]],w,b.data()+size_t(l)*w);
        V<double> a(size_t(512)*k), prod(size_t(512)*w);
        for(int r=0;r<int(todo.size());r+=512){
          int m=min(512,int(todo.size())-r);
          for(int l=0;l<m;l++){
            auto t=todo[r+l];
            auto &v=s.map[t.i][t.l];
            assert(int(v.size())==k);
            copy_n(v.data(),k,a.data()+size_t(l)*k);
          }
          mul(m,k,w,a.data(),b.data(),prod.data());
          for(int l=0;l<m;l++){
            auto t=todo[r+l]; auto v=prod.data()+size_t(l)*w;
            if(!t.sgn) {
              auto dst=val[t.dst];
              for(int q=0;q<w;q++)dst[q]=red(I(v[q]));
            } else {
              auto dst=(*rows)[t.dst]+off;
              for(int q=0;q<w;q++)dst[q]=red(dst[q]+t.sgn*I(v[q]));
            }
          }
        }
      }
      if(next)for(int i=0;i<n;i++)for(int k:s.cu.ids[color[i]^c]){
        auto &v=next->map[i][k]; v.resize(size);
        copy_n(val[ids[i][k]],w,v.data()+off);
      }
    }
  }
  // Last-degree output in row echelon coordinates. The first columns
  // are the complement of z times the preceding degree.
  void output(Matrix const &b) {
    ofstream f(string(getenv("PROFILE"))+"."+to_string(c),ios::binary);
    f.write((char*)&b.m,sizeof b.m); f.write((char*)&b.w,sizeof b.w);
    f.write((char*)b.data.data(),sizeof(Small)*b.data.size());
    f.close(); assert(f);
  }
  void compute(State *next) {
    Matrix a(nr,slots.size());
    cout<<" c "<<c<<" slots "<<total<<" reduced "<<nr<<" x "<<slots.size()<<" t "<<now()<<flush;
    apply(&a,nullptr,nullptr);
    cout<<" assembled "<<now()<<flush;
    Profile profile(a);
    int z=0;
    for(int k:profile.free) {
      auto [i,l]=slots[k];
      z+=i==0;
      if(next)next->cu.add(c,i,l);
    }
    cout<<" pivots "<<profile.piv.size()<<" free "<<profile.free.size()<<" z "<<z<<" t "<<now()<<endl;
    if(!next && getenv("PROFILE"))output(profile.back(a));
    if(next){
      Matrix b=profile.back(a);
      apply(nullptr,&b,next);
    }
  }
};
#ifndef SYM_RANK_LIBRARY
int main(int argc,char **argv){
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
  State s; s.read();
  int last=argc>1 ? atoi(argv[1]):5;
  int target=argc>2 ? atoi(argv[2]):26;
  assert(last>=3 && last<=6 && target<nc);
  for(int d=3;d<=last;d++){
    cout<<"degree "<<d<<", previous "<<s.cu.size()<<endl;
    State t; t.pr=s.cu;
    for(auto &m:t.map)m.resize(s.cu.size());
    for(int h=0;h<nc;h++){
      int c=h^26;
      if(!s.cu.size(c) || (d==last && target>=0 && c!=target))continue;
      Block block(s,c);
      block.compute(d==last?nullptr:&t);
    }
    s=std::move(t);
    if(d==5 && last>5 && getenv("SAVE5"))s.save(getenv("SAVE5"));
  }
}
#endif
