"""Export orbital representatives after diagonal_orbits.py. Discovery only."""
from pathlib import Path
import sys
import time
import resource

import numpy as np
from diagonal_orbits import SIGNS, DATA, FOLDER


def main():
    start=time.perf_counter()
    x = np.load(FOLDER/("orbit-%d.npy"%int(sys.argv[1])))
    tags=[]
    for y in x:
        small = [i for i in range(1,16) if np.max(abs(y-y*SIGNS[i]))<1e-6]
        assert len(small)<=1
        if small:
            y[SIGNS[small[0]]<0]=0
        tags.append(small[0] if small else 0)
    path = Path(sys.argv[2])
    np.savez_compressed(path,diagonal=DATA.diagonal().copy(),centers=x,
                        stabilizers=np.array(tags,dtype=np.uint8))
    print("candidates",len(x),path,"seconds",time.perf_counter()-start,
          "maxrss",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    main()
