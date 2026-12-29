# Integer skew-conference cores

These are explicit instances of established skew Hadamard constructions. Each file `q.txt` contains $q$ lines of $q$ symbols. The entries `+`, `-`, `0` mean $1,-1,0$. The matrix $S$ is real skew-symmetric, has zero diagonal and row sums, is unimodular off the diagonal, and satisfies
$$
 SS^{\mathsf T}=qI-J .
$$
Here $J$ denotes the all-ones matrix. Thus $iS$ is a Hermitian skew Paley type core with square $qI-J$.

## Reproduction

In this directory run these commands with Python 3.10 or newer. Only the standard library is needed.

```sh
python3 -B generate.py
python3 -B generate.py 35 123 183
python3 -B rediscover.py
python3 -B generate.py --write
```

The first command verifies all 16 stored matrices by direct integer dot products, checks the signs and row sums, and compares the files byte for byte with freshly generated data. The second restricts verification to the specified core orders. The optional third command repeats the search for the ten small cyclic row certificates. The last command regenerates the text files. The searches and their pruning are unnecessary for verification.

## Construction and sources

All rows of each skew Hadamard $H$ have squared norm $q+1$, with $HH^{\mathsf T}=(q+1)I$ and $H+H^{\mathsf T}=2I$. Conjugate $H$ by the diagonal matrix of its first row and subtract the identity. This gives
$$
 \begin{pmatrix}0&\mathbf1^{\mathsf T}\\-\mathbf1&S\end{pmatrix}.
$$
The product with its transpose is $qI$, proving the desired core properties.

* For $q=35,51,67,91,99,115,147,155,171,195$ use the [Goethals–Seidel array](https://pure.tue.nl/ws/files/1944329/Metis198626.pdf) with circulants of order $n=(q+1)/4$. The program `rediscover.py` independently recovers witnesses for these known orders. Its arguments, if any, are circulant orders $n$. For an overview of earlier constructions, see [Đoković, introduction](https://arxiv.org/pdf/0704.0640).
* For $q=187$ the four negative supports before reindexing are the nonzero quadratic residues modulo 47 and $X_1,X_2,X_3$ from [D. Ž. Đoković, Proposition 2.1](https://arxiv.org/pdf/0704.0640#page=3), also tabulated in [SageMath](https://github.com/sagemath/sage/blob/develop/src/sage/combinat/matrices/hadamard_matrix.py#L3153-L3156). In row $r=0,1,2,3$ read position $2j+r\bmod47$ of the original row at new position $j$. Each row's autocorrelations are permuted by the common doubling of shifts.
* For $q=75,123,203,219$ use [E. Spence's construction](https://www.sciencedirect.com/science/article/pii/0012365X77900097), with $p=(q-1)/2=37,61,101,109$ respectively. See also [SageMath's description and implementation](https://github.com/sagemath/sage/blob/develop/src/sage/combinat/matrices/hadamard_matrix.py#L2913-L2989). Work in $\mathbb F_p[r]/(r^2-2)$, generate the multiplicative group by $a+r$ and take exponents of elements with first coordinate 1, equivalently trace 2. Reduce modulo $4(p+1)$ to obtain the relative difference set $D$ containing zero and invariant under multiplication by $p$. Split $D\cup(D+p+1)$ by its residue modulo 8, retaining residues $1,0,2,3$ in that order. For each residue project modulo $(p+1)/2$ to obtain a support. Use $+1$ on a support and $-1$ off it, and negate the first row. This indexes all rows by the same unit multiple of the usual CRT quotient coordinate.
* For $q=183$ double the order-92 matrix using the [standard skew doubling](https://github.com/sagemath/sage/blob/develop/src/sage/combinat/matrices/hadamard_matrix.py#L3762-L3768) with upper blocks $H,H$ and lower blocks $-H^{\mathsf T},H^{\mathsf T}$.

For every Goethals–Seidel input, a set bit at index $j$ in an integer mask means the first row is $-1$ at $j$, counting from zero. The circulants are $A,B,C,D$ and reversal $R$ acts by $j\mapsto-j$. Their summed periodic autocorrelation must vanish at every nonzero shift. Also $A+A^{\mathsf T}=2I$. The array is
$$
 \begin{pmatrix}
 A&BR&CR&DR\\
 -BR&A&-D^{\mathsf T}R&C^{\mathsf T}R\\
 -CR&D^{\mathsf T}R&A&-B^{\mathsf T}R\\
 -DR&-C^{\mathsf T}R&B^{\mathsf T}R&A
 \end{pmatrix}.
$$
The generator checks all input identities, and the direct tests on the output prove the result even without assuming correctness of the construction.

## Search details

For each searched order, `CASES` specifies a unit multiplier, a flag requiring symmetric last three rows where useful, and three absolute row sums. The signed first row has sum one because its nonzero positions come in opposite pairs. The four squared sums total $4n$. Assign letters on the multiplier orbits in the cyclic group. The first row uses opposite signs on opposite orbits. The last three rows search the indicated orbits subject to their sums. The periodic autocorrelations are invariant under multiplication by the multiplier and negation, so record them only at representatives of these orbit pairs.

For a row with circulant Gram matrix $P$, filter by the necessary inequalities $v^{\mathsf T} P v\le4n v^{\mathsf T}v$ for selected integer vectors $v$. The vectors use a rational polynomial approximation to cosines solely to choose directions. All tests use integers and every choice of directions is valid because the other Gram matrices are positive semidefinite. Pack signed autocorrelations in base $1024$ and match opposite pairwise sums by a dictionary. The total absolute contribution in a digit is at most $4n<1024$, so a vanishing integer implies vanishing of each digit by induction. Every selected witness is also tested without packing by the separate generator.

These are reproducibility inputs, with no priority claim for the designs. GPT-6, used through OpenAI Codex, generated the code and notes on 29 December 2026.
