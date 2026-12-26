// Multiply the homogeneous quotient after imposing the rank-three minors.
// Uses the existing exact multiplication/elimination routines from sym_rank.cpp.
#define SYM_RANK_LIBRARY
#include "sym_rank.cpp"
int main(int argc,char **argv) {
  assert(argc==3);
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
  State s;
  for(auto &c:color)cin>>c;
  int a,b;cin>>a>>b;
  for(int k=0;k<a+b;k++){
    int c,i,j;cin>>c>>i>>j;assert(cin);
    if(k<a)s.pr.add(c,i,j);else s.cu.add(c,i,j);
  }
  for(int i=0;i<n;i++)for(auto w:s.pr.v){
    V<Small> v(s.cu.size(color[i]^w.c));
    for(auto &k:v){cin>>k;assert(cin && k<p);}
    s.map[i].push_back(std::move(v));
  }
  int last=atoi(argv[1]);
  for(int d=4;d<=last;d++){
    State t; t.pr=s.cu;
    for(auto &m:t.map)m.resize(s.cu.size());
    for(int c:{0,2,8,10,16,18,24,26}){
      Block block(s,c);
      // Multiplication of the zero vector contributes nothing.
      for(int j=0;j<n;j++)if(!s.cu.size(color[j]^c))block.tasks[j].clear();
      block.compute(&t);
    }
    cout<<"degree "<<d<<" total upper "<<t.cu.size()<<endl;
    if(!t.cu.size())break;
    if(d==6) {
      ofstream f(argv[2]);
      f << t.pr.size() << ' ' << t.cu.size() << '\n';
      for(int i=0;i<n-1;i++)for(int j=0;j<t.pr.size();j++){
        for(auto y:t.cu.v){
          int a=(y.c==(color[i]^t.pr.v[j].c)) ? t.map[i][j][y.id] : 0;
          f << a << ' ';
        }
        f << '\n';
      }
    }
    s=std::move(t);
  }
}
