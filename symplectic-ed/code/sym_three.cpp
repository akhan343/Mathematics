// Projection through degree four with additional fourth minors of a rank-three matrix.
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
struct Extra {
  Matrix var, cub;
  V<array<int,8>> tasks;
  void init(ifstream &f,State const&s) {
    var=Matrix(32,64);
    cub=Matrix(3136,s.cu.size());
    readN(f,var.data.data(),var.data.size());
    readN(f,cub.data.data(),cub.data.size());
    int k; readN(f,&k,1);
    tasks.resize(k);
    readN(f,tasks.data(),tasks.size());
  }
  // Laplace expansion of a fourth minor times the cubic reduction tables.
  void impose(State &t) {
    State u; u.pr=t.pr;
    for(auto &m:u.map)m.resize(t.pr.size());
    for(int c:{0,2,8,10,16,18,24,26}){
      int w=t.cu.size(c);if(!w)continue;
      Matrix out(tasks.size(),w);
      for(int i=0;i<32;i++){
        auto const &ids=t.pr.ids[color[i]^c];
        if(ids.empty()) continue;
        Matrix a(tasks.size(),ids.size()),b(ids.size(),w);
        for(int j=0;j<b.m;j++) copy_n(t.map[i][ids[j]].data(),w,b[j]);
        for(int j=0;j<a.m;j++){
          auto &k=tasks[j];
          for(int v=0;v<4;v++){
            int coeff=(v%2?-1:1)*var[i][k[2*v]]; if(!coeff)continue;
            auto z=cub[k[2*v+1]];
            for(int l=0;l<b.m;l++) a[j][l]=red(a[j][l]+coeff*z[ids[l]]);
          }
        }
        Matrix ab=product(a,b);
        for(int j=0;j<out.m;j++)for(int l=0;l<w;l++)out[j][l]=red(out[j][l]+ab[j][l]);
      }
      Profile r(out); Matrix x=r.back(out);
      cout<<"minors "<<c<<" width "<<w<<" free "<<x.w<<" t "<<now()<<endl;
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
};
int main(int argc,char **argv){
  assert(argc==4);
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
  ifstream f(argv[1],ios::binary);assert(f);
  State s;Extra e;
  readN(f,color,n);
  int a,b; readN(f,&a,1);readN(f,&b,1);
  for(int k=0;k<a+b;k++){
    int w[3];readN(f,w,3);
    if(k<a)s.pr.add(w[0],w[1],w[2]);else s.cu.add(w[0],w[1],w[2]);
  }
  for(int i=0;i<n;i++)for(auto w:s.pr.v){
    V<Small>v(s.cu.size(color[i]^w.c));readN(f,v.data(),v.size());
    s.map[i].push_back(std::move(v));
  }
  e.init(f,s);assert(f.peek()==EOF);
  // The final word of the trivial sector is the pure power of x0.
  assert(s.cu.v[s.cu.ids[0].back()].first==0);
  assert(s.cu.v[s.cu.ids[0].back()].rest==s.pr.size()-1);
  for(int d=4;d<=atoi(argv[2]);d++){
    State t;t.pr=s.cu;
    for(auto&m:t.map)m.resize(s.cu.size());
    for(int c:{0,2,8,10,16,18,24,26}){
      Block block(s,c);
      for(int j=0;j<n;j++)if(!s.cu.size(color[j]^c))block.tasks[j].clear();
      if(block.slots.empty())continue;
      assert(size_t(block.nr)*block.slots.size()<100000000);
      block.compute(&t);
    }
    if(d==4)e.impose(t);
    assert(!t.cu.ids[0].empty());
    auto const &top=t.cu.v[t.cu.ids[0].back()];
    assert(top.first==0 && top.rest==t.pr.ids[0].back());
    cout<<"degree "<<d<<" total upper "<<t.cu.size()<<endl;
    if(!t.cu.size())break;
    if(d==atoi(argv[2])){
       t.save(argv[3]);
       break;
    }
    s=std::move(t);
  }
}
