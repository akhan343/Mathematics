# Five-parameter pencil and block extensions

Checked on 2026-12-29 in the [standalone project](../lakefile.toml) with the pinned Lean toolchain and manifest. The module is [RA17.Four](../lean/RA17/Four.lean). From the project root run

```sh
lake build RA17.Four
python3 -B code/examples/verify.py code/examples/four.json code/examples/twelve.json
```

All principal theorems print their transitive axiom dependencies. The only axioms reported were `propext`, `Classical.choice`, `Quot.sound`. No external polynomial checker is trusted by Lean. The Python command is a separate exact check of the serialized data.

## Size four

The [paper's small pencil](../code/examples/explicit.tex) acts on the real parts first, then the imaginary parts. Its real matrix in `RA17.Four.matrix` is

$$
 B=\begin{pmatrix}
 x-2t & y+s & 2s & t-z\\
 y-s & -x-2t & z-t & 2s\\
 2s & z+t & x+2t & y-s\\
 -z-t & 2s & y+s & -x+2t
 \end{pmatrix}.
$$

The Lean statements below are in namespace `RA17.Four`.

| Declarations | Checked content |
|:---|:---|
| `rows_injective`, `energy_zero` | Each of the four row lists is injective. For any real matrix of rank at most two, the sum $F$ of squares of the sixteen three-by-three minors vanishes. Here each row or column set is used once, in increasing order. |
| `sos`, `energy_lower` | For every real $x,y,z,s,t$, putting $P=x^2+y^2+z^2$, $Q=s^2+t^2$, the polynomial $2F(B)-4(P+Q)^3$ equals $P(2P-13Q)^2+3PQ^2+356Q^3+128z^2Q(P+Q)$. The proof expands the determinants in Lean and checks the identity with `ring`. Nonnegativity gives $F(B)\ge2(P+Q)^3$. |
| `rank`, `injective`, `dim`, `highRank` | Every nonzero real parameter vector gives rank at least three. The linear pencil is injective, has five-dimensional range and satisfies `HighRank 2` in size four. |
| `tests_kernel`, `tests_uniform`, `mu_4_1` | The listed eleven real measurements have kernel exactly the pencil range. They separate every pair of matrices of rank at most one, giving $\mu(4,1)\le11$. |

The integer coefficient rows in `readings` follow the order in [four.json](../code/examples/four.json), with zero-based row-major indexing. `tests` forms the matrices of these linear functionals on the elementary matrix basis. Lean checks the literal definitions in its source. It does not import or parse JSON.

## Extensions

The underlying construction of adding nonsingular blocks appears in the [archived index manuscript](literature.md) and [Yang–Wang, Lemma 2.1(c)](https://hexagonmath.org/pdf/2612.01101v1). The following formal statements use the [orthogonal design library](../lean/RA17/Clifford/Design.lean) of this project.

* `block_rank` and `extend_rank` give the lower rank bound obtained by adjoining a full-rank block. The proof uses a nonvanishing minor of the initial block and the determinant of the whole appended block.
* `extension_dim` and `attained_add` prove that $k$ attainable dimensions in size $a$ remain attainable in size $a+b$ at the same threshold $c\le a$, given a verified $\ell$-parameter orthogonal design in size $b$ with $k\le\ell$. `M_le_M_add` specializes to $k=M(a,c)$ and needs the corresponding design-size hypothesis.
* `lifted_rank` and `five_le_M` use the first five coordinates of an order-eight design and $l$ copies up to simultaneous row and column permutations. For every natural $l$, including zero, nonzero inputs give rank at least $3+8l$ in size $4+8l$.
* `coordinates_pencil`, `checks_zero` and `wideMap_zero` provide explicit measurements for an arbitrary linear block $T(v)$ appended to $B(v)$. The output contains the eleven measurements of the leading block, all off-diagonal block entries and the final block minus $T$ applied to the parameters read from five leading-block entries. The finite equivalence numbering this list has no mathematical effect.
* `lifted_kernel`, `lifted_uniform`, `mu_le_sub_five` and `mu_12_5` prove the kernel equality and uniformity of these measurements for $d=4+8l$ and $2r<d$. They give $\mu(d,r)\le d^2-5$, in particular $\mu(12,5)\le139$. The Lean formula uses an octonion table with rational readout coefficients. The independent Python extension uses signed tensor blocks and clears denominators. Both instantiate the block method. No equality between their serialized rows is claimed.

These results establish sufficiency. The matching obstructions for the counts 11 and 139 are conventional inputs in the [bounds comparison](bounds.md). They are outside the scope of this Lean module.
