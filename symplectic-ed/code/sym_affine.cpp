// Residue-field-only calculation after homogeneous degree six.
// Compile separately. No assertion about length at independent parameters.
#define SYM_RANK_LIBRARY
#include "sym_rank.cpp"
#include <memory>
using Matrices = array<Matrix,nc>;

Matrix readmat(string path) {
  ifstream f(path,ios::binary);
  int m,w;
  f.read((char*)&m,sizeof m); f.read((char*)&w,sizeof w);
  assert(f && m>0 && w>0 && m<200000 && w<20000);
  Matrix a(m,w); f.read((char*)a.data.data(),sizeof(Small)*a.data.size());
  assert(f && f.peek()==EOF);
  return a;
}
void writemat(Matrix const &a,string path) {
  ofstream f(path,ios::binary);
  f.write((char*)&a.m,sizeof a.m); f.write((char*)&a.w,sizeof a.w);
  f.write((char*)a.data.data(),sizeof(Small)*a.data.size());f.close();assert(f);
}
// Compute a batch of rows of a matrix product, allowing a permutation
// of both input and output rows. Pack only one strip of the right side.
void scatter(V<Small const *> const &x,Matrix const &y,V<Small*> const &out) {
  int r=x.size(), k=y.m;
  assert(r==int(out.size()));
  if(!r)return;
  constexpr int panel=768;
  V<double> a(size_t(min(r,panel))*k), b(size_t(k)*min(y.w,panel));
  V<double> t(size_t(panel)*panel);
  for(int off=0;off<y.w;off+=panel) {
    int w=min(panel,y.w-off);
    for(int j=0;j<k;j++)copy_n(y[j]+off,w,b.data()+size_t(j)*w);
    for(int i=0;i<r;i+=panel){
      int m=min(panel,r-i);
      for(int l=0;l<m;l++) copy_n(x[i+l],k,a.data()+size_t(l)*k);
      mul(m,k,w,a.data(),b.data(),t.data());
      for(int l=0;l<m;l++) {
        auto ptr=out[i+l]+off; auto src=t.data()+size_t(l)*w;
        for(int q=0;q<w;q++)ptr[q]=red(I(src[q]));
      }
    }
  }
}
void multiply(Matrix const &x,Matrix const &y,Matrix &z,int offset=0){
  assert(x.w==y.m && z.m>=offset+x.m && z.w==y.w);
  V<Small const *> rows;
  V<Small*> out;
  for(int i=0;i<x.m;i++){rows.push_back(x[i]);out.push_back(z[offset+i]);}
  scatter(rows,y,out);
}
// The last rows represent z times the preceding basis. The last
// coordinate vectors occur among them because z is eliminated last.
struct Kernel {
  V<int> free, dep;
  Matrix relations;
  Kernel()=default;
  Kernel(Matrix const &b,int h) {
    int w=b.w-1;
    for(int l=h-1;l>=0;l--) {
      auto v=b[b.m-h+l];
      int a=0; while(a<b.w && !v[a])a++;
      if(a==w && a<b.w && v[a]==1 && all_of(v+a+1,v+b.w,[](Small z){return !z;})){
        free.push_back(l);w--;
      } else dep.push_back(l);
    }
    reverse(free.begin(),free.end());
    relations=Matrix(dep.size(),h);
    for(int i=0;i<int(dep.size());i++){
      auto row=relations[i];
      auto v=b[b.m-h+dep[i]];
      for(int j=0;j<=w;j++)assert(!v[j]);
      row[dep[i]]=1;
      for(int j=0;j<int(free.size());j++)row[free[j]]=red(-v[w+1+j]);
    }
  }
};
struct Stream {
  State s;
  ifstream f;
  Stream(string file):f(file,ios::binary) {
    f.read((char*)color,sizeof color); assert(f);
    s.load(file,true);
    f.seekg(sizeof(int)*(n+2)+sizeof(Word)*(s.pr.size()+s.cu.size()));
    assert(f);
  }
  void next(int i,int c,V<V<Small>> &table) {
    table.resize(s.pr.size());
    for(int l=0;l<s.pr.size();l++){
      int b=color[i]^s.pr.v[l].c, len=s.cu.size(b);
      if(!i || !s.cu.size(b^c))f.seekg(len*sizeof(Small),ios::cur);
      else {
        table[l].resize(len);
        f.read((char*)table[l].data(),len*sizeof(Small));
      }
    }
    assert(f);
  }
};
// Expand x_i times a basis word. If the word starts with j<i,
// use the already expanded x_j times the previous product table.
struct Expand {
  Stream stream;
  State const &s;
  int c, w;
  Block block;
  Matrix profile;
  array<Matrix,n> action;
  Expand(string file,int c,Matrix b):stream(file),s(stream.s),c(c),
    w(b.w),block(s,c),profile(std::move(b)) {assert(profile.m==block.slots.size());}
  void make(int i) {
    V<V<Small>> table;
    stream.next(i,c,table);
    auto &m=action[i];
    m=Matrix(s.cu.size(color[i]^c),w);
    for(int k=0;k<profile.m;k++){
      auto [a,b]=block.slots[k];
      if(a==i)copy_n(profile[k],w,m[s.cu.v[b].id]);
    }
    for(int j=0;j<i;j++){
      V<Small const *> rows;
      V<Small*> out;
      for(int k:s.cu.ids[color[i]^c]){
        auto q=s.cu.v[k];if(q.first!=j)continue;
        assert(table[q.rest].size()==action[j].m);
        rows.push_back(table[q.rest].data());out.push_back(m[q.id]);
      }
      scatter(rows,action[j],out);
    }
  }
};
// Only the commutation consequences actually used are required.
// Additional rows can be harmlessly omitted.
void eliminate(Matrix &rows,int z){
  Profile e(rows);
  int t=0;
  for(int i:e.free)t+=i>=rows.w-z;
  cout<<" relations "<<e.piv.size()<<" remain "<<e.free.size()<<" z "<<t<<" t "<<now()<<endl;
  for(int i=0;i<int(e.piv.size());i++)fill(rows[i],rows[i]+e.piv[i],0);
  rows.m=e.piv.size(); rows.data.resize(size_t(rows.m)*rows.w);
}
#ifndef SYM_AFFINE_LIBRARY
int main(int argc,char **argv){
  assert(argc>=5);
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
  string file=argv[1], root=argv[2];
  int c=atoi(argv[3]),end=atoi(argv[4]);
  assert(c>=0 && c<nc && end>0 && end<n);
  Expand a(file,c,readmat(root+"."+to_string(c)));
  array<Kernel,nc> kernels;
  for(int i=0;i<=end;i++) {
    int h=c^color[i]; if(kernels[h].relations.w) continue;
    kernels[h]=Kernel(readmat(root+"."+to_string(h)),a.s.cu.size(h));
    cout<<" z-kernel "<<h<<" size "<<kernels[h].dep.size()<<endl;
  }
  Matrix rows(0,a.w);
  for(int i=0;i<=end;i++) {
    a.make(i);
    if(!i)continue;
    auto &v=kernels[c^color[i]].relations;
    int old=rows.m; rows.m+=v.m;rows.data.resize(size_t(rows.m)*rows.w);
    multiply(v,a.action[i],rows,old);
    if(i==end || i==3){
      cout<<" c "<<c<<" through "<<i<<flush;
      eliminate(rows,kernels[c].free.size());
    }
  }
  if(argc>5)writemat(rows,argv[5]);
}
#endif
