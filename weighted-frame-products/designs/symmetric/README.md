# Real symmetric conference cores

## Order 65

Run `python3 designs.py` in this directory to generate the candidate in memory, verify it with exact integer arithmetic and compare the checked-in file byte for byte. Use `python3 designs.py --write` to regenerate the text. Python 3.10 or later suffices with no external packages. The strings use `+` and `-` for the two signs and `0` on the diagonal.

The graph is [Oleg Gritsenko's construction](https://arxiv.org/abs/2102.05432). The three integer masks encode the edge-orbit representatives given by [SageMath's GritsenkoGraph](https://github.com/sagemath/sage/blob/develop/src/sage/graphs/generators/smallgraphs.py#L3177-L3215), in different coordinates. In the notation of that source the group generators are $a=q$ and $b=p$. They act regularly on each nontrivial orbit, with base vertices 1 and 33. A group element $a^i b^j$ has index $i+16j$, for $0\le i<16$ and $0\le j<2$. Bit $k$ of a mask specifies a neighbor at group index $k$ of the corresponding base vertex. The script develops these unordered edges by left translation using the quaternion group law. The fixed vertex is adjacent to the entire first orbit.

The constructed matrix assigns minus one to edges and plus one to nonedges off the diagonal. It has vanishing row sums and square $65I-J$. These checks are performed directly, without relying on the attribution or the automorphism data.

## Order 441

Run `python3 -B mathon.py` in this directory to reconstruct the graph, verify its core by integer row products and compare [441.txt](441.txt) byte for byte. Use `python3 -B mathon.py --write` to regenerate the text. The Python requirements and sign convention are the same as for order 65.

[mathon.py](mathon.py) specializes [R. Mathon, *Symmetric Conference Matrices of Order $pq^2+1$*, Theorem 4.1](https://doi.org/10.4153/CJM-1978-029-1) to $t=2$, $p=9$, $q=7$. For the block coordinates see also [SageMath's pseudocyclic graph construction](https://github.com/sagemath/sage/blob/develop/src/sage/graphs/generators/families.py#L3715-L3851). The base graph is the $3\times3$ rook graph. The nine blocks use the cyclic Latin square of differences modulo 9 represented in $[-4,4]$. Vertices are ordered lexicographically as $(u,x,y)$ in $\mathbb Z/9\mathbb Z\times\mathbb F_7^2$.

The graph has parameters $(441,220,109,110)$. Its signed core $S$ is symmetric with zero row sums and $S^2=441I-J$. Adding one row and column of ones with a new zero diagonal entry gives a conference matrix of order 442, hence a frame in dimension 221. The graph construction also gives dimension 441 directly.
