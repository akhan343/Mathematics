// Sparse quartic identities. Compute solutions of A*X=B by blocked
// elimination over F_1009. The Lean tests use only the resulting X.
#define SYM_RANK_LIBRARY
#include "sym_rank.cpp"

int main() {
  ios::sync_with_stdio(false);
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
  int dims[3]; cin.read((char*)dims,sizeof dims);assert(cin);
  int rows=dims[0],lhs=dims[1],rhs=dims[2];
  assert(rows==7280 && lhs==9073 && rhs>0 && rhs<2048);
  Matrix a(rows,lhs+rhs);
  cin.read((char*)a.data.data(),a.data.size()*sizeof(Small));assert(cin);
  Profile profile(a);
  cerr<<"quartic rank "<<profile.piv.size()<<" time "<<now()<<endl;
  assert(profile.piv.empty() || profile.piv.back()<lhs);
  profile.free.clear();
  for(int i=lhs;i<a.w;i++)profile.free.push_back(i);
  Matrix out=profile.back(a);
  for(int i=0;i<lhs;i++)for(int j=0;j<rhs;j++)out[i][j]=red(-out[i][j]);
  cout.write((char*)out.data.data(),size_t(lhs)*rhs*sizeof(Small));assert(cout);
}
