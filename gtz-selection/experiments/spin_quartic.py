"""Independent integer expansion of the harmonic quartic from spin.tex."""
from itertools import combinations_with_replacement, permutations, product


def table(p,q,r,d,e,f,g,h,i):
    v = [
        [-p-q,p,q,d,e,-h-i],
        [p,-p-r,r,f,-e-g,h],
        [q,r,-q-r,-d-f,g,i],
        [d,f,-d-f,p,-h-i,-e-g],
        [e,-e-g,g,-h-i,q,-d-f],
        [-h-i,h,i,-e-g,-d-f,r],
    ]
    # Unfold from the six symmetric entries to nine ordered entries.
    pos = [0,3,4,3,1,5,4,5,2]
    return tuple(tuple(v[a][b] for b in pos) for a in pos)


def mul(A, B):
    BT = tuple(zip(*B))
    return tuple(tuple(sum(a*b for a,b in zip(x,y)) for y in BT) for x in A)


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def partial(A):
    """Three times the traceless partial trace."""
    return tuple(tuple(3*sum(A[3*i+c][3*j+c] for c in range(3)) -
                       (tr(A) if i == j else 0)
                       for j in range(3)) for i in range(3))


def trmul(A,B):
    return sum(a*b for x,y in zip(A,zip(*B)) for a,b in zip(x,y))


def verify():
    F = [table(*(int(i==j) for j in range(9))) for i in range(9)]
    pairs = list(product(range(9),repeat=2))
    products = {(j,k): mul(F[j],F[k]) for j,k in pairs}
    traces = {a: tr(products[a]) for a in pairs}
    D = {a: partial(products[a]) for a in pairs}

    def coeff(j,k,l,h):
        u,v = (j,k),(l,h)
        return (90*trmul(products[u],products[v])-16*trmul(D[u],D[v])
                -21*traces[u]*traces[v])

    count = 0
    for a in combinations_with_replacement(range(9),4):
        c = sum(coeff(*perm) for perm in set(permutations(a)))
        if c:
            raise ArithmeticError((a,c))
        count += 1
    return count


if __name__ == '__main__':
    print(f'All {verify()} coefficients of the harmonic quartic vanish.')

