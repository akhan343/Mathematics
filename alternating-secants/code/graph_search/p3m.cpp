#define TR31_LIBRARY
#include "discover.cpp"
#include <iostream>
int trial(int k,int r,int h,int z,const Vec&c,int seed){
 int n=k+r+h+z;
 Vec widths{k,r,h};
 Table sets,frames;
 Vec cols,tmp;
 subsets(n,3,0,tmp,sets,widths);
 Stream rand{uint64_t(seed)};
 for(int g=0;g<9;g++)for(int j=0;j<c[g];j++){
   int t=g<2?0:g<5?1:g<7?2:3;
   int carrier=g==4?2:(g==1||g==6||g==8)?1:0;
   bool partial=g==3;
   int idx=frames.size();
   Vec tag(n);
   for(int t=0,left=0;t<3;t++){
    for(int i=0;i<widths[t];i++)tag[left++]=t+1;
   }
   Vec piv;
   for(int i=0;i<n;i++)if((!t||tag[i]!=t)&&(!carrier||tag[i]!=carrier))piv.push_back(i);
   if(carrier)for(int i=0;i<n;i++)if(tag[i]==carrier)piv.push_back(i);
   if(piv.size()<3)return -1;
   if(carrier)for(int i=0;i<n;i++)if(tag[i]==carrier){piv[2]=i;break;}
   Vec v(3*n);
   for(int i=0;i<n;i++){
    bool bad=t&&tag[i]==t;
    bool chart=i==piv[0]||i==piv[1]||i==piv[2];
    for(int s=0;s<3;s++){
      if(!bad&&!(carrier&&s!=2&&tag[i]==carrier))v[3*i+s]=chart?(i==piv[s]):rand.next();
      if(t?(bad&&(!carrier||s<2)&&(!partial||s==2)):
        carrier?((s==2&&tag[i]==carrier)||(s<2&&!chart)):(!chart||(i==piv[0]&&s==0)))cols.push_back((idx*3+s)*n+i);
    }
   }
   frames.push_back(v);
 }
 Vec lookup(frames.size()*3*n,-1);
 int R=sets.size(),C=cols.size();
 for(int i=0;i<C;i++)lookup[cols[i]]=i;
 vector<float> mat(R*C);
 for(int i=0;i<R;i++)for(int l=0;l<frames.size();l++)for(int u=0;u<3;u++)for(int j=0;j<3;j++){
  int col=lookup[(l*3+j)*n+sets[i][u]];
  if(col<0)continue;
  auto at=[&](int b,int s){return frames[l][3*sets[i][(u+b)%3]+(j+s)%3];};
  mat[i*C+col]=mod(at(1,1)*at(2,2)-at(1,2)*at(2,1));
 }
 return int(selectMinor(mat,R,C,cols).rows.size())-min(R,C);
}
int main(){
 int k,r,h,z;while(cin>>k>>r>>h>>z){
 Vec c(9); for(int i=0;i<9;i++)cin>>c[i];
 int q=trial(k,r,h,z,c,1);
 if(q<0)q=max(q,trial(k,r,h,z,c,2));
 cout<<q<<endl;
 }}
