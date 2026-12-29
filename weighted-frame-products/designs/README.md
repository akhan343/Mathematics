# Explicit conference cores

The [skew directory](skew/README.md) contains 16 real skew-symmetric cores from Goethals–Seidel arrays, Spence's finite-field construction and doubling. The [symmetric directory](symmetric/README.md) contains the order-65 Gritsenko and order-441 Mathon graph cores. Both directories cite the constructions and describe the inputs. Each text file encodes one matrix row per line with `+`, `-` and `0` for the two signs and the zero diagonal.

## Reproduce the inputs

Run these commands from the project root with Python 3.10 or later. The scripts need only the standard library. They reconstruct the matrices, check the signs, symmetry type, row sums and row products over the integers, and compare the text files byte for byte.

```sh
python3 -B designs/skew/generate.py
python3 -B designs/symmetric/designs.py
python3 -B designs/symmetric/mathon.py
```

Add `--write` to any command to regenerate its text files. To regenerate the Lean sources from those files and check the resulting index, run

```sh
python3 -B designs/index.py
lake build FR09.DesignIndex
```

[index.py](index.py) overwrites `FR09/Designs.lean`, `FR09/Further.lean`, `FR09/Symmetric.lean` and `FR09/DesignIndex.lean`. Its two explicit skew lists include 15 orders. Order 67 is an additional Python example already covered by Paley's prime construction. The index includes both symmetric cores. Its `knownDim_sound` theorem covers 19 dimensions from the two graph constructions and the 17 borderings. A separate product theorem gives dimension 245 from the order-35 skew core and a seed of order 14.

## How Lean checks the packed rows

[emit.py](emit.py) packs row $i$ as $w_i=\sum_j b_{ij}512^j$, with $b_{ij}=1$ exactly at minus signs. [Bits.lean](../FR09/Bits.lean) checks the word length, binary digits, zero diagonal digits and order $n<511$. Since $512\equiv1\bmod511$ and at most $n$ digits are set, $w_i\bmod511$ counts the minus signs exactly. The same operation on the bitwise XOR of two rows gives their Hamming distance $D_{ij}$.

The initial sign matrix has entries $1-2b_{ij}$ including a $+1$ diagonal. The checker requires $n=2(w_i\bmod511)+1$, so replacing that diagonal by zero gives zero row sums. For $i\ne j$ it checks the appropriate symmetry and
$$
n+2(b_{ij}+b_{ji})=2D_{ij}+1.
$$
This subtracts the two diagonal contributions from the initial dot product $n-2D_{ij}$, giving $-1$. Hence the real core $S$ has $SS^{\mathsf T}=nI-J$. Lean uses $S$ for symmetric inputs and $iS$ for skew inputs, so both yield Hermitian cores.

The emitted proofs use `decide +kernel`. For order 441, [chunks.py](chunks.py) generates 37 consecutive ranges of at most 12 rows. [Chunks.lean](../FR09/Chunks.lean) joins these proofs with `extendCheck` and recovers the full test with `checkedRows`. The Lean proofs concern the embedded integers. The Python comparisons separately check the files from which those integers are generated.
