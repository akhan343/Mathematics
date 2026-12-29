#!/usr/bin/env python3
"""Exploratory smaller terminal tests by slicing the carrier block.

This program studies alternative sufficient tests. Run at the root after
obtaining both transcripts. The optional sample mode is exploratory only.
"""
from argparse import ArgumentParser
from collections import Counter
from subprocess import run
from tempfile import TemporaryDirectory
import os
from functools import cache
from pathlib import Path


MIN_QUARTIC = 8


@cache
def split(p, width, last, counts):
    usual = 8 if p == 4 else 5
    a, *rest = counts
    target = usual**(p-2)*last-p*a
    costs = [x for w in [usual]*(p-2)+[last] for x in (p*w, (p-1)*w)]
    assert sum(x*y for x,y in zip(costs,rest)) == width*target
    if width >= (MIN_QUARTIC if p == 4 else 4):
        # Minimize squared deviations from proportional counts.
        size = width//2
        options = {0: (0, ())}
        for scale, total in zip(costs, rest):
            other = {}
            for old, (score, v) in options.items():
                for j in range(1+min(total, (size*target-old)//scale)):
                    mass = old+j*scale
                    proposal = score+(size*total-width*j)**2, v+(j,)
                    if mass not in other or proposal < other[mass]:
                        other[mass] = proposal
            options = other
        if size*target in options:
            x = options[size*target][1]
            y = tuple(u-v for u,v in zip(rest,x))
            return split(p,size,last,(a,*x))+split(p,width-size,last,(a,*y))
    # Permuting blocks B,C,... before the final tag preserves the test.
    sorted_pairs = sorted(zip(rest[:-2:2],rest[1:-2:2]))
    reduced = (a, *(v for pair in sorted_pairs for v in pair), *rest[-2:])
    return ((p,width,last,reduced),)


def targets(log, p):
    for line in Path(log).read_text().splitlines():
        fields = dict(word.split("=") for word in line.split()[2:])
        widths = tuple(map(int,fields["h"].split(",")))
        if not widths[-1]:
            continue
        counts = tuple(map(int,fields["groups"].split(",")))
        assert not any(counts[:3]) and not any(counts[1::3]) and not counts[5]
        data = (counts[3], *(x for i,x in enumerate(counts[6:]) if i % 3 != 1))
        yield p,widths[0],widths[-1],data


def order(item):
    p,w,t,c = item
    return w*t*(8 if p == 4 else 5)**(p-2)


def discovery(p, tmp, accelerate):
    # Build a temporary copy of the search allowing a smaller carrier block.
    w, file = (8, "mixed") if p == 4 else (5, "quintic")
    source = Path("code",file+".cpp").read_text()
    cases = [(f"(i=={p-1}?n-{(p-1)*w}:{w})",
              f'(i=={p-1}?n-{(p-2)*w}-h[0]:i==0?atoi(getenv("SLICE")):{w})'),
             (f"t?(t-1)*{w}:0", f"t>1?h[0]+(t-2)*{w}:0"),
             (f"kind==2?{w}:0", "kind==2?h[0]:0"),
             (f"i>={w}", "i>=h[0]")]
    for old,new in cases:
        assert old in source
        source = source.replace(old,new)
    program = tmp/"slice.cpp"
    program.write_text(source)
    exe = tmp/"slice"
    flags = ["-DUSE_ACCELERATE","-framework","Accelerate"] if accelerate else []
    run(["c++","-O3","-std=c++17","-Icode",*flags,program,"-o",exe],check=True)
    return exe


def padded(path, p, width, last):
    # Embed in the original A block by appending zero rows to the slice,
    # leaving the leading lexicographic row indices unchanged.
    w = 8 if p == 4 else 5
    shift = w-width
    lines = [list(map(int,l.split())) for l in path.read_text().splitlines()]
    h, *frames, rows, cols = lines
    assert len(frames) == h[3] and h[4] == width and h[-3] == last
    assert set(rows) == set(range(h[-2]))
    old_n = h[2]
    h[2] += shift
    h[4] = w
    for frame in frames:
        i = 2+width*p
        frame[i:i] = [0]*(shift*p)
    for i,j in enumerate(cols):
        t,e = divmod(j,old_n)
        cols[i] = t*h[2]+e+(shift if e >= width else 0)
    path.write_text("".join(" ".join(map(str,line))+chr(10) for line in lines))


def sample(p, tests, verify, accelerate):
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        exe = discovery(p,tmp,accelerate)
        out = tmp/"sample.txt"
        result = Counter()
        for test in sorted(tests):
            _,width,last,counts = test
            n = width+last+(p-2)*(8 if p == 4 else 5)
            data = [0,0,0,counts[0],0,0]
            for x,y in zip(counts[1::2],counts[2::2]):
                data.extend((x,0,y))
            env = dict(os.environ, SLICE=str(width), VECLIB_MAXIMUM_THREADS="1")
            for seed in (42,43):
                trial = run([exe,out,str(n),str(p),str(seed),*map(str,data)],
                            env=env,capture_output=True,text=True)
                if trial.returncode == 1:
                    continue
                trial.check_returncode()
                padded(out,p,width,last)
                replay = run([verify.resolve(),out],capture_output=True,text=True,env=env,check=True)
                assert f"order={order(test)} " in replay.stdout
                result["positive"] += 1
                break
            else:
                result["unresolved"] += 1
        print("Sample results",p,dict(result))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sample", type=Path, help="path to verify.cpp executable")
    parser.add_argument("--accelerate",action="store_true",help="use Accelerate for search on macOS")
    parser.add_argument("--quartic-two",action="store_true",help="also split quartic width four in two")
    args = parser.parse_args()
    global MIN_QUARTIC
    MIN_QUARTIC = 4 if args.quartic_two else 8
    for p, log in [(4,"logs/verify-mixed.log"),(5,"logs/verify-quintic-signed.log")]:
        items = list(targets(log,p))
        cuts = [split(*test) for test in items]
        unique = {v for tests in cuts for v in tests}
        print("Degree",p,"original terminal count",len(items),"pieces per test",sorted(Counter(map(len,cuts)).items()))
        print("New tests by order",sorted(Counter(map(order,unique)).items()))
        print("Cubic work ratio",sum(order(x)**3 for x in unique)/sum(order(x)**3 for x in items))
        if args.sample:
            probes = {v for group in cuts[::max(1,len(cuts)//24)] for v in group}
            sample(p,probes,args.sample,args.accelerate)


if __name__ == "__main__":
    main()
