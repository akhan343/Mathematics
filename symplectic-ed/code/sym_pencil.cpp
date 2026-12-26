// Retain multiplication by a few invariant variables on two sectors.
// The associated graded calculation needs only the newest columns.
#define SYM_AFFINE_LIBRARY
#include "sym_affine.cpp"
int mrk(Matrix a){return Profile(a).piv.size();}
Matrix product(Matrix const &a,Matrix const &b) {
  Matrix c(a.m,b.w);
  multiply(a,b,c);return c;
}
void pencil(V<Matrix> a,int base) {
  int r=a.size(), h=base;
  for(int d=6;d<=10;d++){
    int w=a[0].w, m=a[0].m;
    Matrix images(r*m,w);
    cout<<" degree "<<d<<" before "<<h<<" extra "<<w<<" total "<<h+w<<" generating ranks";
    for(int i=0;i<r;i++){
      copy(a[i].data.begin(),a[i].data.end(),images[i*m]);
      images.m=(i+1)*m;
      int v=mrk(images);
      cout<<" "<<v<<flush;
      if(v==w)break;
    }
    // Each relation x_i (x_j l) - x_j (x_i l) is zero. After
    // projecting to the newest degree the lower pieces drop out.
    int nr=r*(r-1)/2*m;
    Matrix b(nr,w*r);
    int l=0;
    for(int i=1;i<r;i++)for(int j=0;j<i;j++)for(int k=0;k<m;k++){
      auto row=b[l++];
      copy_n(a[j][k],w,row+(r-1-i)*w);
      for(int t=0;t<w;t++)row[(r-1-j)*w+t]=red(-I(a[i][k][t]));
    }
    Profile e(b);
    cout<<" pairs "<<nr<<" x "<<b.w<<" pivots "<<e.piv.size()<<" new "<<e.free.size()<<" t "<<now()<<endl;
    assert((d==6 && e.free.size()==9) || (d==7 && e.free.empty()));
    if(e.free.empty())break;
    auto back=e.back(b);
    for(int i=0;i<r;i++){
      a[i]=Matrix(w,back.w);
      copy_n(back[(r-1-i)*w],w*back.w,a[i].data.begin());
    }
    h+=w;
  }
}
int main(int argc,char **argv){
  assert(argc>=6);
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
  string file=argv[1],root=argv[2];
  int c=atoi(argv[3]),r=atoi(argv[4]);
  assert(c==26 && r>=2 && r<=8);
  Matrix b=readmat(root+"."+to_string(c));
  Matrix a=readmat(argv[5]);
  Profile e(a);
  Matrix reduce=e.back(a);
  cout<<" c "<<c<<" reduction "<<reduce.m<<" to "<<reduce.w<<endl;
  Matrix cut=product(b,reduce);
  Expand ex(file,c,std::move(cut));
  int m=ex.s.cu.size(c);
  Kernel k(ex.profile,m);
  assert(m==4226 && ex.w==3643 && k.free.size()==3423);
  int z=k.free.size(),w=ex.w-z;
  cout<<" z "<<z<<" top "<<w<<" t "<<now()<<endl;
  V<Matrix> top;
  ex.make(0);
  for(int i=1;i<=r;i++){
    assert(!color[i]);
    ex.make(i);
    auto &x=ex.action[i];
    Matrix proj(m,w);
    for(int l=0;l<m;l++)copy_n(x[l],w,proj[l]);
    int first=mrk(proj), second=mrk(product(k.relations,x));
    assert(first==220 && second==0);
    cout<<" i "<<i<<" rank "<<first<<" ker image rank "<<second<<" t "<<now()<<endl;
    top.push_back(std::move(proj));
    if(argc>6)writemat(x,string(argv[6])+"."+to_string(i));
  }
  if(argc>6)writemat(ex.action[0],string(argv[6])+".0");
  pencil(std::move(top),z);
}
