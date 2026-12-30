# Independent audit of the packed solver for KE-01

**Scope.** This is a separate AI-agent review dated 30 December 2026. I read the [catalog problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/KE-01/README.md), [workshop Problem 2.5](https://arxiv.org/html/2602.05394v3#S2.SS4), the three manuscripts `packed.tex`, `quadratic.tex`, `doubling.tex`, and the Lean modules identified below. The checks concern the packed algorithms. They do not certify novelty, floating-point behavior or a bit bound. This review is independent of the main authoring agent. It is not human peer review.

**Finding.** I found no violation of the catalog bound for exact ordered-real arithmetic with comparisons, adaptive fair coins and direct input access. The qualification matters. A single register can contain a number with an arbitrarily long integer or fractional expansion. The arithmetic proof charges for constructing and reading the packed values with ordinary operations. One can charge one step per comparison as well and retain the same asymptotic bound for the quadratic solver. A bounded-word or comparison-free interpretation would require a separate argument.

The most direct result to check is `KE01.KE_01` in `lean/KE01/Main.lean`. Its proof uses the quadratic construction, avoiding any question about uniform generation of multiplication programs. Lean verifies a high-level operation count assigned to the stated kernels. The correspondence of those assignments to elementary instructions is a separate semantic check, given below. There is no verified compiler from the entire solver to a real-register machine.

## Does the conclusion match the question?

* The input has finitely many distinct column slots per row. The nonzero hypothesis identifies their total count with $N$. Coordinates can be bucketed by row and column in $O(n+N)$ steps. Nonsingularity gives $n\le N$. No factorization, singular vectors or spectral endpoints are inputs.
* The predicate on the determinant is invertibility over the reals. The singular values come from Mathlib's Euclidean map in descending order with index zero first. Indices $k$ and $n-1$ therefore implement exactly the promised ratio. The output norm is the square root of a sum of squares. The theorem covers even zero right hand sides. A failure marker defaults to the zero vector, and the mass of successful returns before this replacement already reaches $0.99$.
* The realized tree is independent of $\omega$. The theorem `quadratic_solver` gives the stronger power $k^2$ with constant $10^{84}13^{26}$ and logarithmic exponent 26 for the formal charges. At $k=0$ the two outlier terms vanish. For integer $k\ge1$, $k^2\le k^\omega$ for every $\omega>2$. The comparison applies without evaluating any such real power. Neither constant depends on the input.
* In the optional fast-inversion version, `Arithmetic.Multiplication` is a family of finite decision trees with a uniform field-operation bound. Leaves select existing operands. Each arithmetic gate pays one and each comparison is free under that premise. The interface does not require a computable program generator or a comparison bound. Hence a claim about total instruction count for this version would need corresponding guarantees on the supplied multiplication routine. The quadratic theorem needs none of these assumptions.

## Mathematical checks and attempted failure cases

**Scale and unbounded condition numbers.** After normalizing the largest entry to one, $1\le\sigma_1\le n$. The Rayleigh certificate implies $a=\sigma_n^2\le4s$ at any advancement, including those caused by bad random outcomes. The new scale is $s/4$, giving the invariant $a\le16s$ on every reachable trial. Hence $j\le2+\log_2(n\kappa_2(A))$. No estimate of $\sigma_n$ is needed to stop. The branch $k\le\kappa$ uses Sidney Holden's residual-stopped CGLS argument. It avoids a hidden $\log\kappa$ cost when the supplied bound enormously overestimates the true ratio. The baseline's sparse step and residual test have charges $4N+12n+4$ and $2N+5n+3$, respectively, after one $2N$ initialization. The hard branch has $\kappa<k<n$.

**Rounding and adversarial spectra.** Even if rounding deletes an entire column, only the perturbation bound $\|A-C\|\le\sqrt{s}/4$ is needed for the rounded matrix $C$. The right singular tail gives $\|Cx\|\le(4\kappa+1/4)\sqrt{s}\|x\|$ there. Thus at most $k$ eigenvalues of $Z=CC^\top/h$ exceed one, where $h=64\kappa^2s$. Repeated eigenvalues at the cutoff can all be placed in the low part. Rank deficiency of $C$ is harmless because of the positive ridge. A highly nonnormal $A$ changes none of these estimates.

**Sampling and cancellation.** For the normalized paper sketch, after the sign bound the largest squared row length divided by the inclusion probability is at most $R=1/(10^4L)$ for partial sampling. Conditional on signs, the selectors are independent. The summed variance norm is at most $R$ because $(vv^\top)^2=\|v\|^2vv^\top$ and the rows resolve the identity. At deviation $1/2$, [Tropp's Theorem 1.4](https://arxiv.org/pdf/1004.4389#page=4) gives exponent at least $3/(28R)>1000L$ for each sign. The overflow probability is added separately. Conditioning on the row count before applying Bernstein could break independence. The Lean proof uses its own moment bounds and pads or zeros the sketch. Full inclusion and an empty high subspace cause no rank problem.

For a unit vector split as high plus low, the low part of the powered vector has norm at most one. Even if its image cancels the high image, the latter has norm at most $\|F^\top x\|+2^L$. The embedding lower bound on the powered high part and the $2\ell$-th root in Jensen's inequality absorb this loss for $\ell=10L$. This gives $Z\preceq2(I+FF^\top)$ in the paper construction. In Lean the filter uses $Z/16$, with a looser constant in the ridge comparison. Applying the inverse-compression identity to $C$ yields the stated two-sided preconditioner estimates. No eigenvalue gap, coherence bound or rectangular dense basis is used.

**Nonlinear approximate solves.** For the direct three-term recurrence, the local error is taken at the actual perturbed operand. Summing the second-kind polynomial bounds gives $2m^2 2^{3L-1000L}\le2^{-988L}$, enough to close the no-clipping induction. For the doubled recurrence in Lean, set $E_i(x)=x-R_i(Gx)$ and denote the exact linear error by $J_i$. The composition identity for $E_{i+1}$ follows by substituting $G E_i(x)$ as the second right hand side. Insert $J_i(E_i(x))$ between the two compositions. If the relative discrepancy in energy norm is $\eta\le1$, the resulting discrepancy before the scalar weight is at most $3\eta$. With weight at most two, the squared discrepancy grows by at most 36, within the reserve of 64. No Lipschitz assumption on the rounded callback is implicit. Normalization by the largest magnitude with a guarded zero case yields uniform relative error. For the physical solve the energy norm with $G=A^\top A$ equals the residual norm after subtracting the exact solution. For the shifted solve, $G\succeq sI$ transfers the estimate to the Euclidean error of the scaled inverse.

**Posterior test and adaptive sampling.** The sign event gives the stronger squared estimate $\|y\|^2\ge2^{-20L-1}$ directly. This is the estimate needed for the factor $6n$ in the paper's Rayleigh quotient, before weakening the norm bound to $2^{-10L-1}$. The low-eigenvalue contribution is at most $n3^{1-20L}$. The resulting certificate has slack much larger than either implementation's power error. A trial uses new signs independent of the sketch. Conditional on a good sketch, if $s\le a$ the final candidate succeeds whenever needed. If $a<s$, missing all useful probes has probability at most $(11/12)^{1000L}$. Combining the sketch and test losses at each reachable prefix, then summing over trials, avoids conditioning on future success. The formal tree enforces fresh independent bits and charges all draws. Its work statement quantifies over every outcome, including bad paths.

## Elementary operation audit

Writing $d$ for padded dimension and $r$ for the dense width, the Lean version has $r\le d\le2n$ as well as $r\le10^{20}(k+1)L^8$. Both bounds are needed. The second controls setup. The first prevents an extra outlier factor in every solve.

| Stage | How to realize the formal charges |
|---|---|
| Normalize and set clocks | `Clocks.lean` gives a $3N+1$ scan and reciprocal. Scale stored entries and the right hand side with $N+n$ multiplications. Double $\varepsilon$ until reaching $n$ and multiply the spectral interval's lower endpoint by four until reaching its upper endpoint. Integer doublings find the recursive depth. The logarithms in specifications do not require a logarithm gate. |
| Sketch | A trial needs $d(1+2e)+1000Ln$ fair bits, where $e\le L$ is computed by the sampler. Scan the mask once to list the selected indices in increasing order. Padding, gathering and scattering require copying. Each signed Walsh call costs at most $(L+1)d$ arithmetic operations. |
| Round sparse entries | Process only stored slots. A rounded zero can be removed from both orientations using the same zero test. The input conversion reserves the halving loop and a rescaling multiplication per slot. |
| Decode signed digits | Put $M=2^w$ and radix $4M$. Subsequent signed digits have magnitude in total at most $M/(4M-1)\le1/3$ after scaling to the current place. With endpoint digits $\pm M$ the translated rounded argument stays in $[0,4M)$. The bounded search needs $w+2$ levels and at most $4w+12$ charged steps per digit, plus three to update the remainder. |
| Construct the core | For each $z=20L,20L+1$, generate one geometric vector. One Walsh application on each end surrounds $z$ sparse pairs on the integer matrix, costing at most $4zN$ for the pairs. Only the final $r$ coordinates are decoded, at $O((1+r^2)L^2)$ cost. For $t=2^{-j-2}$, the formal coefficients of the two moments are $h(t^2/(16h))^{20L}$ and $t^2(t^2/(16h))^{20L}$. The remaining term is $hI$. This checks the additional factor 16 and the exponent of the second moment. |
| Packed multiplication | Prepare the left operand by packing down each column. Each ordinary right-hand-side vector gives one scalar dot product with the packed columns. Decoding and rescaling yields all output entries. There is no multiplication of two packed vectors. One whole small product in the Lean inversion costs at most $500000p^2(1+r^2)$, where $p$ is the inversion parameter below. |
| Apply the correction | Reuse the prepared small inverse. Each application uses both factored directions, each with $10L$ pairs on the sparse rounded input, scaling, one more sparse product and a Walsh application. One rounded dense action takes $O((1+r)L^2)$ operations. `KE01.Quadratic.action_charge` bounds the total by $10^8 L^2N$. |
| Double the degree | A depth-$i$ solve has $2^i$ leaves and $2^i-1$ internal nodes. Each internal node uses one shifted Gram action and vector updates. Compute the shift sequence once or reconstruct it up to the needed level and reuse the penultimate value in the weight. Here $2^i\le409600L\kappa$ and $i\le4L$. |
| Check and stop | Each probe uses $10L$ solves and one exact test costing $2N+4n+2$ arithmetic operations after the powers. The nonzero test reuses the squared norm. The final residual test uses $2N+5n+2$ arithmetic operations after computing the candidate. These tests use a constant number of extra comparisons. The formal trial computes both the candidate and all tests once and shares their results. |

**Two distinct quadratic inversions.** The paper rounds $K$ once and rounds each iterate, with $p=10^4L^2$. The identity $I-(2X-XK_1X)K_1=(I-XK_1)^2$ needs no commutation. The new error from rounding is bounded by $r2^{-20p}\|K_1\|\le2^{1-18p}$. Through $4p+4$ steps the geometric accumulation is at most $2^{5-14p}$, smaller than the initial slack. Clearing denominators of both dyadic products at each step uses $O(p)$ bits per entry, so the small solve is $O(r^2p^2)$ in this version.

In Lean, `IdealInverse` and `RoundedInverse` instead use $p=100000L^2$, start at $2^{-4p}I$ and take $8p$ steps with two separately rounded products at each step. The small matrix has entry bound $2^p$ and quadratic form lower bound $2^{-p}I$. As $r\le2^p$, the scaled spectrum lies in $[2^{-5p},1]$. The ideal residual decays by repeated squaring. The computed iterates stay entrywise within $2^{20pi-1000p^2}$ of the ideal ones through step $i=8p$. The final error to the exact inverse is at most $2^{-p}$ per entry. This proof permits nonsymmetric numerical errors. The final packed action uses precision parameters at $2L$. The inverse charge is $10^{10}p^3(1+r^2)$, absorbed into $10^{70}L^{22}(N+k^2)$ together with all other kernel setup. The two arguments therefore have different local precisions and work estimates. Both fit the stated global logarithmic exponent.

**Sharing and cost semantics.** `Work` is a pair of value and charge. The arithmetic meaning relies on implementing the listed kernels with sharing. In particular, retain both sparse orientations, keep the moments computed for `Quadratic.inverse` for the single setup charge in `assemble`, and reuse each preprocessed callback and trial result. A `PowerApply.Pair` stores a mathematical matrix for its specification. Only the forward and adjoint functions are required for arithmetic. Expanding the matrix field in a strict implementation could construct a dense Gram. Similarly, `Kernel.encode` specifies the support of matrices whose stored slots are already known. It must be implemented by those lists. The recursive measure involving a singular value is a proof of termination only. These implementation choices are explicit because arbitrary evaluation of Lean definitions need not have the prescribed arithmetic cost.

There are $10000L^2+1$ doubled solves per formal trial, so the preceding counts permit $O(N\kappa L^5)$ work beyond setup. The setup itself is $O((N+k^2)L^{22})$. All reached values of $L$ and the trial count are $O(1+\log(n\kappa_2(A)/\varepsilon))$. The more conservative formal exponent 26 covers both. The quadratic path does not call a fast multiplication routine.

## Independent checks run

I re-elaborated these sources against the project's built dependencies using Lean 4.37.0-rc1. All exited successfully. This is a targeted replay with existing dependencies. A fresh build and a project-wide dependency audit are separate checks.

```sh
lake env sh -c '
set -e
for mod in Arithmetic PackedInput PackedOuter PackedBits Resolution \
           IdealInverse RoundedInverse CoreSize QuadraticCost \
           QuadraticAction QuadraticSolver Main
do
  lean "lean/KE01/$mod.lean"
done'
```

The transitive axiom reports for `KE01.KE_01`, `KE01.quadratic_solver`, `KE01.Quadratic.contract`, `KE01.Quadratic.invert_spec`, `KE01.sparse_outlier_deflation` and `KE01.TracePower.PackedOuter.coordinate_fair` each listed only `propext`, `Classical.choice` and `Quot.sound`.

I also exhausted 33,427 signed radix vectors and 15,625 small packed matrix-vector products using the following independent exact rational check. Endpoints, negative high digits, cancellation and the orientation of the packed operand are represented. Both counts passed. This test is limited to the encoding step and supplies no asymptotic evidence.

```python
from fractions import Fraction as F
from itertools import product

def unpack(x, q, w):
    M, out = 2**w, []
    for _ in range(q):
        y = x + M + F(1, 2)
        a = F(0)
        for i in range(w + 1, -1, -1):
            b = a + 2**i
            if b <= y:
                a = b
        digit = a - M
        x = 4 * M * (x - digit)
        out.append(digit)
    assert x == 0
    return tuple(out)

def pack(xs, w):
    return sum(x * F(1, 4 * 2**w)**i for i, x in enumerate(xs))

cases = 0
for w, q in [(0, 7), (1, 5), (2, 4), (3, 3), (6, 2)]:
    for xs in product(range(-2**w, 2**w + 1), repeat=q):
        assert unpack(pack(xs, w), q, w) == xs
        cases += 1
print(cases)

for a, b, c, d, u, v in product(range(-2, 3), repeat=6):
    s = u * pack((a, c), 3) + v * pack((b, d), 3)
    assert unpack(s, 2, 3) == (a*u + b*v, c*u + d*v)
print(5**6)
```
