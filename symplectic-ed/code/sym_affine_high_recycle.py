"""Sextic cancellations for the affine quintic projection.

Generate 721 relations by weighted commutations with zero sextic part.
Generate 82 more by adding multiples of those 721 to the commutations.
Only the resulting row weights and the 803 quintic relations need to
be stored for kernel checking.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys

import numpy as np

from sym_affine_high_tables import matrix
from sym_rank import HERE, require


SOURCE = r"""
#define SYM_AFFINE_LIBRARY
#include "sym_affine.cpp"

constexpr int high=3377, low=4226, total=7603, first=721, last=82;
constexpr int comm=1767, full=comm+6*first;

void selected(Matrix& a) {
  auto r=readmat("relations.6");
  ifstream meta("comm.6");
  V<array<int,3>> keys(r.m);
  V<int> rows;
  for(int s=0;s<r.m;s++){
    auto &k=keys[s]; meta>>k[0]>>k[1]>>k[2]; assert(meta);
    auto [i,j,l]=k;
    if ((j==2 && ((i>=3 && i<=5 && l<145) || (i==6 && l<42))) ||
        (i==4 && j==3 && (l<654 || (669<=l && l<674) || l==676)) ||
        (i==5 && j==3 && l<630)) rows.push_back(s);
  }
  sort(rows.begin(),rows.end(),[&](int s,int t){return keys[s]<keys[t];});
  assert(rows.size()==comm && r.w==total);
  ofstream out("high6.jobs");
  for(int s=0;s<comm;s++) {
    auto [i,j,l]=keys[rows[s]];
    out<<i<<" "<<j<<" "<<l<<"\n";
    copy_n(r[rows[s]],total,a[s]);
  }
}

void reduce(Matrix& a, Matrix& weights, Matrix& relations, int begin, int count) {
  // Appending an identity records every row operation. Later pivot
  // columns inside the appended identity never modify earlier rows.
  assert(a.w==total+a.m);
  for(int i=0;i<a.m;i++)a[i][total+i]=1;
  Profile e(a);
  int rank=lower_bound(e.piv.begin(),e.piv.end(),total)-e.piv.begin();
  assert(rank==(begin==0 ? 1767 : 3960));
  int end=rank-count;
  for(int i=0;i<count;i++) assert(e.piv[end+i]==high+begin+i);
  cout<<"input rows "<<a.m<<" rank "<<rank<<" quintic relations "<<count
      <<" t "<<now()<<endl;
  for(int i=count-1;i>=0;i--) {
    auto row=a[end+i];
    auto dst=relations[begin+i];
    auto w=weights[begin+i];
    copy_n(row+high+begin+i,low-begin-i,dst+begin+i);
    copy_n(row+total,a.m,w);
    for(int j=i+1;j<count;j++) {
      int z=dst[begin+j];
      if(!z)continue;
      for(int l=begin+j;l<low;l++)dst[l]=red(dst[l]-z*relations[begin+j][l]);
      for(int l=0;l<a.m;l++)w[l]=red(w[l]-z*weights[begin+j][l]);
    }
    assert(dst[begin+i]==1);
  }
}

void products(Matrix& a, Matrix const& relations) {
  int cut[]={4226,2372,951,54,0,0,0,0};
  Stream s("five");
  array<V<V<Small>>,7> B;
  for(int i=0;i<=6;i++)s.next(i,26,B[i]);
  for(int i=1;i<=6;i++) {
    array<Matrix,7> v;
    for(int r=0;r<=i;r++)v[r]=Matrix(first,low);
    copy_n(relations[0],first*low,v[i][0]);
    int off=(i==1 ? 1005 : i==2 ? 54 : 0);
    for(int r=i;r>=0;r--) {
      for(int t=0;t<first;t++)copy_n(v[r][t],cut[r],a[comm+(i-1)*first+t]+off);
      off+=cut[r];
      for(int j=0;j<min(4,r);j++) {
        int len=cut[j]-cut[j+1];
        Matrix action(len,low), result(first,low);
        V<Small const *> input;
        V<Small *> output;
        for(int k=0;k<len;k++) {
          int l=j==3 ? k+(k<15 ? 654 : k<17 ? 659 : 660) : j==2 ? k+145 : k;
          assert(B[r].at(l).size()==low);
          copy_n(B[r][l].data(),low,action[k]);
        }
        for(int t=0;t<first;t++) {
          input.push_back(v[r][t]+cut[j+1]);
          output.push_back(result[t]);
        }
        scatter(input,action,output);
        for(int t=0;t<first;t++)for(int k=0;k<low;k++)
          v[j][t][k]=red(v[j][t][k]+result[t][k]);
      }
    }
    assert(off==total);
    cout<<"products by index "<<i<<" t "<<now()<<endl;
  }
}

int main() {
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
  Matrix a(full,total+full), weights(first+last,full), relations(first+last,low);
  selected(a);
  {
    Matrix b(comm,total+comm);
    for(int s=0;s<comm;s++)copy_n(a[s],total,b[s]);
    reduce(b,weights,relations,0,first);
  }
  products(a,relations);
  reduce(a,weights,relations,first,last);
  writemat(weights,"high6.weights");
  writemat(relations,"high6.relations");
}
"""


def compute(work):
    work = work.resolve()
    src = work/'high6.cpp'
    src.write_text(SOURCE)
    compiler = os.getenv('CXX', 'c++')
    libs = ['-framework', 'Accelerate'] if sys.platform == 'darwin' else ['-lblas']
    subprocess.run([compiler, '-std=c++17', '-O3', '-I', str(HERE), str(src), *libs,
                    '-o', str(work/'high6')], check=True)
    subprocess.run([str(work/'high6')], cwd=work, check=True)


def audit(work):
    w = matrix(work/'high6.weights')
    J = matrix(work/'high6.relations')
    require(w.shape == (803, 6093) and J.shape == (803, 4226), 'sextic dimensions')
    require(not np.any(w[:721, 1767:]), 'early products')
    require(np.array_equal(J[:721, :721], np.eye(721)), 'first pivots')
    require(np.array_equal(J[721:, :803], np.eye(82, 803, 721)), 'second pivots')
    C = matrix(work/'action.0')[:803, 220:1789]
    residual = J[:, :803].astype(np.float64) @ C.astype(np.float64) + J[:, 803:2372]
    require(not np.any(residual.astype(np.int64) % 1009), 'quintic coefficients')
    print('All 803 relations agree with the final pencil coefficients.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work', type=Path)
    args = parser.parse_args()
    compute(args.work)
    audit(args.work)
