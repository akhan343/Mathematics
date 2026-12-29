"""Independent component count for Theorem sevenone in research/seven.tex.

Run python3 -B code/seven_components.py from the RA-17 project root.
No modules or data from seven.py are used. See research/referee.md.
"""

from itertools import combinations


def dimensions(support):
    # Rows have labels 0..6, columns 7..13. Only forbidden cells give edges.
    graph = [set() for _ in range(14)]
    entries = 0
    for i in range(7):
        for j in range(7):
            if abs(i-j) in support:
                entries += 1
            else:
                graph[i].add(7+j)
                graph[7+j].add(i)
    rank_one = rank_two = 0
    for mask in range(1, 1 << 14):
        if mask < 128 or mask % 128 == 0:  # Need nonempty rows and columns.
            continue
        unseen = {v for v in range(14) if mask & (1 << v)}
        vertices = len(unseen)
        total = row_components = col_components = 0
        while unseen:
            component = {unseen.pop()}
            stack = list(component)
            while stack:
                new = graph[stack.pop()] & unseen
                unseen.difference_update(new)
                component.update(new)
                stack.extend(new)
            total += 1
            row_components += min(component) < 7
            col_components += max(component) >= 7
        if total == vertices:  # A rank-one rectangle has no forbidden edges.
            rank_one = max(rank_one, vertices - 1)
        if min(row_components, col_components) >= 2:
            rank_two = max(rank_two, vertices + total - 4)
    return entries, rank_one, rank_two


def check():
    group_dims = (4, 8, 6, 4, 4)
    bounds = {}
    print('support  entries  rank1  rank2  codim  required')
    for size in range(1, 6):
        for support in combinations(range(5), size):
            entries, one, two = dimensions(support)
            codim = entries - max(one, two)
            normalized = sum(group_dims[i] for i in support) - (1 if support == (0,) else 2)
            name = ''.join(map(str, support))
            print(f'{name:7} {entries:8} {one:6} {two:6} {codim:6} {normalized+1:9}')
            if codim <= normalized:
                raise ArithmeticError((support, codim, normalized))
            bounds[support] = codim
    return bounds


if __name__ == '__main__':
    print('Passed', len(check()), 'supports.')
