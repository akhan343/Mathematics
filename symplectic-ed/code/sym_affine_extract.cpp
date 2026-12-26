// Extract the actual ordinary words behind the compressed affine tables.
// Input is produced by sym_certificate.run. Rebuild just the metadata of
// degrees two to four, then read the retained degree-five checkpoint.
#define SYM_AFFINE_LIBRARY
#include "sym_affine.cpp"

int main(int argc,char **argv) {
  assert(argc==5);
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
  State s; s.read();
  V<I> words(n);
  iota(words.begin(),words.end(),I(0));
  auto update=[&](Basis const &basis){
    V<I> t;
    for(auto w:basis.v)t.push_back(w.first+64*words.at(w.rest));
    words=std::move(t);
  };
  update(s.cu);
  V<I> lower[2];
  for(int d:{3,4}) {
    State t; t.pr=s.cu;
    for(auto &m:t.map)m.resize(s.cu.size());
    for(int h=0;h<nc;h++) {
      int c=h^26;
      if(s.cu.size(c))Block(s,c).compute(&t);
    }
    s=std::move(t);update(s.cu);
    for(auto j:s.cu.ids[26])lower[d-3].push_back(words.at(j));
  }
  State high; high.load(argv[1],true);
  assert(s.cu.size()==high.pr.size());
  for(int i=0;i<s.cu.size();i++){
    auto a=s.cu.v[i], b=high.pr.v[i];
    assert(a.c==b.c && a.first==b.first && a.rest==b.rest && a.id==b.id);
  }
  update(high.cu);
  Block block(high,26);
  Matrix table=readmat(argv[2]), extra=readmat(argv[3]);
  Profile e(extra);
  Matrix reduce=e.back(extra), cut(table.m,reduce.w);
  multiply(table,reduce,cut);
  assert(cut.m==int(block.slots.size()) && cut.w==3643);
  // Each surviving column is represented by the last slot whose row
  // is the corresponding unit vector. Check this on the reduced table.
  int k=cut.w-1;
  V<I> rep(cut.w);
  for(int i=cut.m-1;i>=0 && k>=0;i--) {
    if(cut[i][k]!=1)continue;
    bool unit=true;
    for(int j=0;j<cut.w;j++)if(j!=k && cut[i][j])unit=false;
    if(!unit)continue;
    auto [j,t]=block.slots[i];
    assert((j==0)==(k>=220));
    rep[k--]=(j==0 ? words.at(t) : j+64*words.at(t));
  }
  assert(k==-1);
  // Sorted words in the earlier bases occur as suffixes of the
  // degree-five representatives, with initial homogenizers omitted.
  for(int d:{3,4}) {
    auto const &v=lower[d-3];
    assert(int(v.size())==(d==3 ? 433 : 1854));
    for(size_t i=0;i<v.size();i++)
      assert(v[i]*(d==3 ? 4096 : 64)==rep[rep.size()-v.size()+i]);
  }
  ofstream out(argv[4]);
  for(int i=220;i<3643;i++)out<<rep[i]<<' ';
  out<<'\n';
  for(int i=0;i<220;i++)out<<rep[i]<<' ';
  out<<'\n';
  for(auto i:high.cu.ids[26])out<<words.at(i)<<' ';
  out<<'\n';
  out.close();assert(out);
}
