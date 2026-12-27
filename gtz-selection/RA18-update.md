# Proposed RA-18 update for OpenProblemsInNLA

**Suggested status remains partially resolved.** This is a draft for review. No submission has been made.

[Volume sampling and real row selection in the GTZ conjecture](gtz.pdf) studies the original real question in [RA-18](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-18/README.md). Write $k=\min(r,n-r)$. For $1\le r<n$ the draft establishes $t(r,n)^2=n$ for $k\le 2$ and

$$
t(r,n)^2\le
\begin{cases}
200n/183 & k=3,\\
4k(n-k+3)/11 & 4\le k\le7,\\
19k(n-k+3)/54 & k\ge8 .
\end{cases}
$$

The rank-three bound is strict even after taking the supremum over row counts of the normalized squared norm. A fourth-moment calculation, volume sampling and an analysis of extremal configurations give weighted mass $183/200$. The higher-rank estimates use hyperplane contractions and the first and third derivatives of a reciprocal polynomial. These upper bounds still exceed the target $n$.

The [rank-three proof](lean/RA18/SpinWave.lean), [rank-four refinement](lean/RA18/DualEquality.lean) and [rank-eight refinement](lean/RA18/Long.lean) include `t_wave`, `t_refined` and `t_long`. The [repeated-simplex construction](lean/RA18/Simplex.lean) gives $t(r,n)^2\ge n$ at every size. See the [volume audit](AUDIT-VOLUME.md) and [higher-degree audit](AUDIT-LONG.md).

At fixed rank $r$, write $C_r=\sup_{n>r}t(r,n)^2/n$. Then $C_r$ increases weakly with rank and $0\le n C_r-t(r,n)^2\le(r(r+1)/2-1)C_r$. Its reciprocal is the optimal weighted mass and an attained minimum in a problem on at most $r(r+1)/2$ rows. In particular the original real conjecture is equivalent to $\liminf_{j\to\infty}t(j,j^2)^2/j^2=1$. The [formal criterion](lean/RA18/Diagonal.lean) does not evaluate this limit.

The [short manuscript](decision.pdf) gives an explicit finite decision problem for every prescribed rank. [Lean](lean/RA18/Bound.lean) proves the equivalence to a single row count and to the absence of bounded integer certificates at that count. Each $C_r$ is algebraic. The cutoff is prohibitive. Along any sequence with both rank and corank tending to infinity, the normalized square tends to $\sup_r C_r$, possibly infinite. For any $C\ge1$, a global bound $t(r,n)^2\le Cn$ is [equivalent](lean/RA18/Flat.lean) to the same bound on equal-length isometries.

The [exact half-rank reduction](lean/RA18/Half.lean) further restricts this to equal-length $2D\times D$ frames with $D$ arbitrarily large, allowing any vanishing relative error. With no error, this is also a question about a [symmetric orthogonal matrix](lean/RA18/Reflection.lean) of order $2D$ with zero diagonal. It must have a principal block of order $D$ with least eigenvalue at least $-1+1/D$. The [written all-aspects extension](flat_all.tex) gives the same limiting supremum under equal lengths along any sequence with rank and corank tending to infinity.

For $k\ge5000$ there is also a [large-rank estimate](lean/RA18/FlagsBound.lean) of $33k(n-k+2048)/106$. The exact coefficient one holds for all row counts at rank three with sufficiently near-equal row lengths by a separate [computer-assisted proof](AUDIT-SPHERE.md). In the equal-length rank-three case only equally repeated tetrahedral lines attain the threshold. The sphere computation is external to Lean.

Additional results follow.

1. For fixed $R$, the conjecture at all sizes with $\min(r,n-r)\le R$ is equivalent to excluding paired weighted obstructions on at most $\binom{R+1}{2}$ rows. With $m=d+k$ rows, the two configurations are $B$ and $\operatorname{diag}(1/\sqrt{u_i(1-u_i)})N$, with $B^\top N=0$, full column ranks $d,k$, and common positive weights of sum one. Each configuration has independent row outer products, lies on a centered ellipsoid and fails weighted covariance selection. For $R=3$ only $d=k=3$ remains. This strengthens the necessary conditions beyond the known reduction to six weighted rows.
2. For $b(U)$ the minimum squared inverse spectral norm, a fixed real isometric block $[a\ B]$ of $m$ rows gives $b([U\otimes a\ \ I\otimes B])\le m b(U)+C(a,B)$. A second estimate bounds normalized growth for any sequence of scalar-input real blocks of uniformly bounded sizes, with the same block used across each level. The standard realification of Holden's displayed three-phase recursion has squared inverse cost exactly two at every depth. For one private column the additive error is zero. This addresses a class of real analogues of [Sidney Holden's complex recursion](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ra18-2026-09-13/manuscript/ra18.tex).
3. Weighted rank-three selection holds for rows on a common level-one homogeneous quadratic surface with non-positive-definite defining form. It also holds for all three-column ternary matrices by a separate finite certificate. The normalized duplicated simplex on eight rows is sharp.
4. A rank-three counterexample would imply a six-row minimum with eight through eleven tight triples. The [lower count](lean/RA18/SwitchSize.lean) is formalized. The upper count and [reduction to 123 systems](seven_short.tex) use written proofs and external exact checks. These systems remain undecided.

The [Lean development](lean/RA18.lean) formalizes the original quantifiers, the rational criterion in both directions, the bounded equivalence, the energy estimates for recursion, the quadric result and a sufficient chain criterion. The ternary calculation is external and checks [49,680 maximal chains](logs/ternary.txt) exactly. [Statement audit](REPORT.md) and [replay instructions](README.md) describe the full scope.

These results build on work by Goreinov, Tyrtyshnikov and Zamarashkin, Nesterenko, Sengupta and Pautov, Sun, Holden, Abdul-Hadi, Acevedo and collaborators, Petkov and Evko. The [literature log](RESEARCH.md) records the related work and verification limits. The draft, proofs and experiments were generated by GPT-6 through OpenAI Codex. No independent human verification is recorded. The universal real conjecture, including the unrestricted weighted six-row problem, remains unresolved by this work.
