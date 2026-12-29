"""Find one simultaneous certificate for the 5 by 17 by 61 example."""
from random import Random
import json
from check_lift import basis, outer, tangent, nullspace, rref, MOD


def find():
    E, F = basis(5), basis(17)
    u, v = E[0], F[0]
    for seed in range(17):
        rng = Random(seed)
        z = (rng.randrange(MOD) for _ in range(62*22))
        pts = [([next(z) for _ in E], [next(z) for _ in F]) for _ in range(62)]
        S = [outer(u, v), [x+y for x, y in zip(outer(E[1], v), outer(u, F[1]))]]
        S += [outer(x, y) for x, y in pts]
        if len(rref(S)[1]) != 64:
            continue
        tests = [tangent(u,v) + [outer(E[1],F[1])]] + [tangent(x, y) for x,y in pts]
        K = [nullspace(S + T) for T in tests]
        if not all(len(k) == 1 for k in K):
            continue
        forms = [k[0] for k in K]
        if all(len(rref(forms[i:i+21])[1]) == 21 for i in range(0, 63, 21)):
            return dict(seed=seed, ordinary=pts, normals=forms)
    raise ValueError("No witness found")


if __name__ == '__main__':
    print(json.dumps(find(), separators=(',', ':')))
