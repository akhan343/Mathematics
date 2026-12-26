// Only the trace quartic is added to the homogeneous prolongation.
// Input is generated in a temporary directory by sym_trace.py.
#define SYM_RANK_LIBRARY
#include "sym_rank.cpp"

template<typename T>void readN(ifstream &f,T *x,size_t k){f.read((char*)x,sizeof(T)*k); assert(f);}
Matrix product(Matrix const&a, Matrix const&b) {
  assert(a.w==b.m);
  Matrix c(a.m,b.w);
  if(!a.m||!a.w||!b.w)return c;
  V<double> u(size_t(a.m)*a.w),v(size_t(b.m)*b.w),w(size_t(a.m)*b.w);
  copy(a.data.begin(),a.data.end(),u.begin());
  copy(b.data.begin(),b.data.end(),v.begin());
  mul(a.m,a.w,b.w,u.data(),v.data(),w.data());
  for(size_t i=0;i<w.size();i++)c.data[i]=red(I(w[i]));
  return c;
}
// The ith row of quartic multiplies variable i by a linear combination
// of the cubic list. Project to each character and reduce in degree four.
void imposeTrace(State &t,Matrix const &quartic) {
    State u; u.pr=t.pr;
    for(auto &m:u.map)m.resize(t.pr.size());
    for(int c:{0,2,8,10,16,18,24,26}){
      int w=t.cu.size(c);if(!w)continue;
      Matrix out(1,w);
      for(int i=0;i<32;i++){
        auto const &ids=t.pr.ids[color[i]^c];
        if(ids.empty()) continue;
        Matrix a(out.m,ids.size()),b(ids.size(),w);
        for(int j=0;j<b.m;j++) copy_n(t.map[i][ids[j]].data(),w,b[j]);
        for(int j=0;j<a.m;j++){
          for(int l=0;l<b.m;l++)a[j][l]=quartic[i][ids[l]];
        }
        Matrix ab=product(a,b);
        for(int j=0;j<out.m;j++)for(int l=0;l<w;l++)out[j][l]=red(out[j][l]+ab[j][l]);
      }
      Profile r(out); Matrix x=r.back(out);
      assert(x.w == w - (c==0 ? 1 : 0));
      for(int j:r.free){
        auto old=t.cu.v[t.cu.ids[c][j]];
        u.cu.add(c,old.first,old.rest);
      }
      for(int i=0;i<n;i++){
        auto const& ids=t.pr.ids[color[i]^c];
        Matrix a(ids.size(),w);
        for(int j=0;j<a.m;j++)copy_n(t.map[i][ids[j]].data(),w,a[j]);
        Matrix b=product(a,x);
        if(b.w)for(int j=0;j<b.m;j++)u.map[i][ids[j]].assign(b[j],b[j]+b.w);
      }
    }
    t=std::move(u);
  }
// Save the suffix links used to state the finite Lean row inclusions.
void saveWords(Basis const& b, int d) {
  if (!getenv("SP03_TRACE_SAVE")) return;
  ofstream f(string(getenv("SP03_TRACE_SAVE"))+".words"+to_string(d),ios::binary);
  for (auto w:b.v) {
    f.write((char*)&w.first,sizeof(int));
    f.write((char*)&w.rest,sizeof(int));
  }
  f.close(); assert(f);
}
int main(int argc,char **argv){
  assert(argc==2);
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
  ifstream f(argv[1],ios::binary);assert(f);
  State s;
  readN(f,color,n);
  int a,b; readN(f,&a,1);readN(f,&b,1);
  assert(a==400 && b==2641);
  cout<<"degree 2 total "<<a<<"\ndegree 3 total "<<b<<endl;
  for(int k=0;k<a+b;k++){
    int w[3];readN(f,w,3);
    if(k<a)s.pr.add(w[0],w[1],w[2]);else s.cu.add(w[0],w[1],w[2]);
  }
  for(int i=0;i<n;i++)for(auto w:s.pr.v){
    V<Small>v(s.cu.size(color[i]^w.c));readN(f,v.data(),v.size());
    s.map[i].push_back(std::move(v));
  }
  Matrix quartic(32,s.cu.size());
  readN(f,quartic.data.data(),quartic.data.size());assert(f.peek()==EOF);
  saveWords(s.pr,2);
  saveWords(s.cu,3);
  for(int d=4;d<=12;d++){
    State t;t.pr=s.cu;
    for(auto&m:t.map)m.resize(s.cu.size());
    for(int c:{0,2,8,10,16,18,24,26}){
      // The pure-power search uses only the invariant quartic block.
      if(d==4 && c!=0 && getenv("SP03_TRACE_FOUR"))continue;
      Block block(s,c);
      for(int j=0;j<n;j++)if(!s.cu.size(color[j]^c))block.tasks[j].clear();
      if(block.slots.empty())continue;
      assert(size_t(block.nr)*block.slots.size()<900000000);
      block.compute(&t);
    }
    if(d==4)imposeTrace(t,quartic);
    if(d==4 && getenv("SP03_TRACE_FOUR")){
      t.save(getenv("SP03_TRACE_FOUR"));
      return 0;
    }
    if (d<=8)saveWords(t.cu,d);
    if (d==10 && getenv("SP03_TRACE_SAVE"))
      t.save(string(getenv("SP03_TRACE_SAVE"))+"."+to_string(d));
    cout<<"degree "<<d<<" total upper "<<t.cu.size()<<endl;
    if(!t.cu.size())return 0;
    s=std::move(t);
  }
  return 1;
}
