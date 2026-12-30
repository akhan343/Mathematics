"""Exact fixture generation. Values and tapes are written out in cases.json."""
from fractions import Fraction as Q


def diag(xs):
    return [[x if i == j else 0 for j in range(len(xs))] for i, x in enumerate(xs)]


def make(name, A, k, *, shape=None, u=1, mode="lean", signs=None,
         words=None, width=None, quality="good", L=10):
    m, d = shape or (len(A), len(A))
    size = 1
    while size < m:
        size *= 2 if mode == "lean" else 4
    signs = signs or ("1011"*size)[:size]
    words = words or [""]*size
    case = dict(name=name, source=[[str(x) for x in row] for row in A],
                shape=[m, d], k=k, shift=str(u), L=L, mode=mode,
                sign_bits=signs, words=words, depth=len(words[0])//2, quality=quality,
                coo=[[i, j, str(A[i][j])] for i in range(m) for j in range(d)
                     if Q(A[i][j])],
                rhs=[str(Q((1 if i % 2 == 0 else -1)*(i+2), i+1)) for i in range(d)])
    case["physical_rhs"] = [str(Q((-1)**i*(i+2), i+1)) for i in range(len(A))]
    if width is not None:
        case["width"] = width
    return case


def fixtures():
    yield make("nonnormal", [[Q(9, 2), "1/8", 0, 0], [0, "1/2", "-1/8", 0],
                             [0, 0, "3/8", "1/8"], [0, 0, 0, "1/4"]], 1)
    yield make("near_cutoff", diag(["257/64", "255/64", "1/2", "1/4"]), 2,
               mode="normalized", words=["00", "00", "10", "11"])
    yield make("tied_above", diag([5, 5, "1/4", "1/2"]), 2, shape=(3, 4),
               mode="normalized", signs="0001", words=["00", "00", "01", "10"])
    yield make("rectangular", diag([8, "1/2", "1/4", "1/2"]), 1,
               shape=(3, 2), mode="normalized", words=["01", "00", "01", "10"])
    yield make("scaled_shift", [[6, "1/4", 0], [0, 1, "1/4"], [0, 0, "3/8"]], 1,
               u="9/4", mode="normalized")
    yield make("annihilated", [[32, "1/2"], [32, "-1/2"]], 1, mode="normalized",
               signs="1111", words=["10", "00", "11", "01"], quality="miss")
    yield make("cap_overflow", diag([64, "1/2", "1/4", "1/4"]), 1,
               width=1, quality="miss")
    yield make("empty_selector", diag([3, "1/2"]), 1, shape=(1, 1),
               mode="normalized", words=["11"], quality="weak")
    yield make("empty_rows", diag(["1/2"]*3), 1, shape=(0, 3))
    yield make("extreme", diag([2**128, "1/2"]), 1, shape=(1, 1))


def stress_cases():
    """Both the scalar and the coupled family have a single large column."""
    for x in ["3/2", 4, "257/64", "17/4", "9/2", 5, 6, 8, 16, 2**16, 2**128]:
        yield make("scalar_" + str(x), diag([x, "1/2"]), 1, shape=(1, 1))
        yield make("coupled_" + str(x), [[x, "1/4"], [0, "1/2"]], 1)


if __name__ == "__main__":
    import json
    print(json.dumps(list(fixtures()), indent=2))
