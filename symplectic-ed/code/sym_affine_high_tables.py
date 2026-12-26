"""Reproduce the compact marked affine tables with invariant multipliers.

Only character 26 is retained from degree four onward. Only the commutations
of two invariant coordinates are needed in degrees five and six. Run with
a working directory argument to retain the local binary checkpoints.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np

import sym_certificate as cert
from sym_rank import HERE, initial, require


PROJECTED = r"""
#define SYM_AFFINE_LIBRARY
#include "sym_affine.cpp"

// The underlying quartics and quintics all begin with a fixed variable.
// Consequently every non-ordered product in this smaller problem can be
// expanded using only the preceding table of the joint character.
void restrict_fixed(Block &b, int d) {
  V<int> index(b.nr,-1);
  int nr=0;
  V<array<int,3>> labels(b.nr);
  for(int j=0;j<n;j++) {
    V<Block::Task> keep;
    for(auto t : b.tasks[j]) {
      if(!t.sgn) {
        assert(!color[t.i] && !color[j]); keep.push_back(t); continue;
      }
      if(color[t.i] || color[j])continue;
      int &r=index[t.dst];
      if(r<0)r=nr++;
      t.dst=r;
      if(t.sgn>0)labels[r]={t.i,j,t.l};
      keep.push_back(t);
    }
    b.tasks[j]=std::move(keep);
  }
  ofstream out("comm."+to_string(d));
  for(int r=0;r<nr;r++) {
    auto [i,j,l]=labels[r];
    assert(i>j);
    out<<i<<" "<<j<<" "<<l<<"\n";
  }
  b.nr=nr;
}

void high(Block &b,int d,State *next) {
  restrict_fixed(b,d);
  assert(b.slots.size()==(d==5?5670:7603));
  assert(b.nr==(d==5?1577:10847));
  Matrix a(b.nr,b.slots.size());
  b.apply(&a,nullptr,nullptr);
  writemat(a,"relations."+to_string(d));
  Profile e(a);
  assert(e.piv.size()==(d==5?1444:1767));
  cout<<"degree "<<d<<"  rows "<<b.nr<<"  slots "<<b.slots.size()
      <<"  pivots "<<e.piv.size()<<"  remaining "<<e.free.size()<<endl;
  Matrix u=e.back(a);
  writemat(u,"normal."+to_string(d));
  if(!next)return;
  for(int k:e.free) {
    auto [i,l]=b.slots[k]; next->cu.add(26,i,l);
  }
  b.apply(nullptr,&u,next);
}

int main(){
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
  State s; s.read();
  s.save("two");
  for(int d=3; d<=6; d++) {
    State t; t.pr=s.cu;
    for(auto &m:t.map)m.resize(s.cu.size());
    for(int h=0; h<nc; h++) {
      int c=h^26;
      if(!s.cu.size(c) || (d>=4 && c!=26))continue;
      Block b(s,c);
      if(d<5)b.compute(&t);
      else high(b,d,d==5?&t:nullptr);
    }
    s=std::move(t);
    if(d==3)s.save("three");
    if(d==4)s.save("four");
    if(d==5)s.save("five");
  }
}
"""


def compile_compact(work):
    compiler = os.getenv("CXX", "c++")
    libs = ["-framework", "Accelerate"] if sys.platform == "darwin" else ["-lblas"]
    # In the full eight-character state the streaming code tests whether
    # another character also exists. Here the criterion is just that the
    # current multiplication has a target among the retained 26-words.
    source = (HERE / "sym_affine.cpp").read_text()
    test = "if(!i || !s.cu.size(b^c))"
    require(source.count(test) == 1, "streaming code changed")
    affine = source.replace(test, "if(!i || !s.cu.size(b))")
    sources = {"sym_affine": affine, "projected": PROJECTED,
               "sym_pencil": (HERE / "sym_pencil.cpp").read_text()}
    for name, text in sources.items():
        file = work / f"{name}.cpp"
        file.write_text(text)
        subprocess.run([compiler, "-std=c++17", "-O3", "-I", str(HERE), str(file),
                        *libs, "-o", str(work / name)], check=True)


def matrix(path):
    with path.open("rb") as f:
        m, n = map(int, np.fromfile(f, np.int32, count=2))
    require(path.stat().st_size == 8+2*m*n, f"size of {path.name}")
    return np.memmap(path, np.uint16, mode="r", offset=8, shape=(m, n))


def state(path):
    """Read projected state metadata and map the 12 invariant tables."""
    with path.open("rb") as f:
        tags = np.fromfile(f, np.int32, count=33)
        def basis():
            n = int(np.fromfile(f, np.int32, count=1)[0])
            return np.fromfile(f, np.int32, count=n*4).reshape(n, 4)
        a, b = basis(), basis()
        off = f.tell()
    require(np.all(b[:, 0] == 26), "joint-character target")
    require((tags == 0).sum() == 12, "invariant count including z")
    size = (len(tags), len(a))
    # Before degree five the inputs can have different characters.
    keep = (tags[:, None] ^ a[:, 0]) == 26
    slots = np.full(size, -1, dtype=int)
    slots[keep] = np.arange(keep.sum())
    require(path.stat().st_size == off+2*keep.sum()*len(b), "multiplication count")
    table = np.memmap(path, np.uint16, mode="r", offset=off, shape=(keep.sum(), len(b)))
    return a, b, slots, table


def export(work):
    a, b, slots, A = state(work / "five")
    require((len(a), len(b)) == (1854, 4226), "degree five dimensions")
    C = matrix(work / "action.0")
    require(C.shape == (4226, 3643), "degree six dimensions")
    D = C[:2372, 220:1789].astype(np.float64)
    for i in range(6):
        # The omitted 1854 input rows correspond to lower degrees.
        # The product has fewer than 2400 summands of size at most 1008^2.
        B = (A[slots[i+1, :1421], :2372].astype(np.float64) @ D).astype(np.int64) % 1009
        if i == 0:
            require(np.all(B[:, 148:] == np.eye(1421)) and not np.any(B[:, :148]), "x")
        if i == 1:
            require(np.all(B[894:1042, :148] == np.eye(148))
                    and not np.any(B[894:1042, 148:]), "y")
        np.save(work / f"beta{i}.npy", B.astype(np.uint16))


def compute(work):
    work = work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    compile_compact(work)
    def run(name, *args, text=None):
        subprocess.run([str(work / name), *args], check=True, cwd=work, text=True, input=text)
    run("projected", text=initial(cert.MARKED, True))
    # The file name used by the existing affine program includes the
    # character. In this one-character run only this table is required.
    out = work / "six.26"
    if out.exists():
        require(out.samefile(work / "normal.6"), "unexpected degree six checkpoint")
    else:
        out.hardlink_to(work / "normal.6")
    run("sym_affine", "five", "six", "26", "6", "reduced")
    run("sym_pencil", "five", "six", "26", "2", "reduced", "action")
    cert.check(work / "action")
    export(work)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", nargs="?", type=Path)
    args = parser.parse_args()
    if args.work:
        compute(args.work)
    else:
        with TemporaryDirectory() as tmp:
            compute(Path(tmp))
