"""Pool discovery results, discard numerical repeats and write candidates for independent checking."""
import numpy as np
import sys
source = np.load("certificates/extra.npz")
new=[]
for p in sys.argv[1:]:
    f=np.load(p)
    if not np.array_equal(f["U"],source["U"]):
        raise ValueError("wrong datum")
    n=len(new)
    for x in f["roots"]:
        if not any(max(abs(x-y))<1e-7*(1+max(abs(x))) for y in new):
            new.append(x)
    print(p,len(f['roots']),'added',len(new)-n,'total new',len(new))
np.savez("build/polar/union.npz", U=source['U'], roots=np.concatenate([source['roots'],new]))
