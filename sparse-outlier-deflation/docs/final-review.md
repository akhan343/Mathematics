# Semantic audit of the packed solver

Reviewed on 30 December 2026. This is an internal AI audit. I contributed the conventional packing argument, `RobustPower`, `PackedOuter` and the schoolbook program in `ArithmeticExample`. My comments on those parts are self-checks. I reviewed the integration, core implementation, probability laws, multiplication interface, solver estimates, and their fit to the problem separately from the authors of those components. This review does not constitute external peer review.

## Finding

[`KE01.sparse_outlier_deflation`](../lean/KE01/Resolution.lean) proves the combined Euclidean residual, success probability and worst-case work bound for a specified algorithm in the repository's model of charged kernels. The packed solver accepts the general [KE-01 inputs](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/KE-01/README.md). Its only external algorithm parameter is a family of exact square multiplication programs at the chosen exponent. The new [static register example](../lean/KE01/ArithmeticExample.lean) supplies that premise at exponent three. I found no unresolved spectral, probability, exponent or arithmetic-count obstruction to the construction under the model described below.

**Formalization boundary.** The model is a finite random computation tree with explicit work annotations. Lean checks the stated costs and theorems about those annotations. Except for the external multiplication programs, there is no general interpreter that derives each annotation from a sequence of arithmetic instructions. The identification of the charges with an implementation uses conventions about sharing, sparse traversal, scalar loops and copying. I checked these conventions below. The result should be described as a theorem in this charged-kernel model. A compiler correctness theorem, actual running time on hardware, or a bound in bit operations would exceed the proof.

The [workshop discussion, p. 14](https://arxiv.org/pdf/2602.05394#page=14) explicitly places the underlying question in infinite-precision Real-RAM arithmetic. Packed register magnitudes and denominators are unrestricted. The argument uses comparisons of exact real numbers. Applying this result to a bounded-word model, an oracle allowing only matvec queries, or a model forbidding comparisons is unjustified. This construction uses packing even with fast multiplication.

## The statement and quantifiers

* `Coordinates n n` stores one finite set of column indices per row with one real number per member. The nonzero-value hypothesis and `Coordinates.count` identify the stored count with `nnz c.mat`. There is no duplicate coordinate. A list of the actual nonzeros and their indices can be bucketed by row and by column in linear time with direct indexing. The client below also constructs a valid coordinate representation for every matrix.
* `IsUnit c.mat.det` means nonsingularity over the reals. [The singular value definition](../lean/KE01/Base.lean) is `KE01.sv`, the ordered singular values of `toEuclideanLin`. The indices `0`, `k` and `n-1` correspond to the first, $(k+1)$st and last singular values. The denominator is positive by `Power.sv_pos`, since $k<n$ forces $n>0$. The supplied ratio need only be an upper bound. No factoring, gap, symmetry, coherence or extra spectral hypothesis occurs.
* The main result even allows $b=0$. `norm₂` is the square root of the sum of squares. `residual_sq` transfers the comparison to the actual unscaled residual. A successful leaf is `some x`. A failed leaf is `none`. A caller requiring a vector on every path can return zero on failure, with no additional field operations and no loss of success probability.
* For the same computation `r`, `r.erase.Safe P` checks every returned answer. `r.erase.mass` gives the probability that a correct answer is actually returned. `r.Within` subtracts the charge for the realized outcome at each node and requires a nonnegative balance at the leaf. Its universal quantification over outcomes includes all zero-probability paths. This rules out replacing a pathwise cost bound with an expectation or proving safety by always failing.
* For the chosen multiplication exponent $\omega>2$ and cost constant $D$, define
  $$
  q_0=18+8\lceil\omega\rceil,\qquad
  U=10^{60}+(3D+4)2^\omega(2\cdot10^{20})^\omega .
  $$
  Expanding `logExponent` and `workConstant` gives $q=q_0+4$ and $C=10^{14} U\,13^q$. The theorem bounds the work by
  $$
  C\,[1+\log(n\kappa_2(A)/\varepsilon)]^q
       \,[N\kappa+k^\omega].
  $$
  These constants precede the data. Rounding the exponent in a logarithmic factor does not round the exponent of $k$. The formula is loose. Its role is uniformity.
* `PackedOuter.Spec` is conditional in [the outer module](../lean/KE01/PackedOuter.lean). `packed_spec` in [Resolution](../lean/KE01/Resolution.lean) discharges its correctness, setup and action fields for the actual `Radix.build`. A `Fast` value on its own permits arbitrary work annotations. The principal theorem uses `Arithmetic.Multiplication.fast`, whose value and charge come from [the arithmetic program semantics](../lean/KE01/Arithmetic.lean).

## Interpreting the multiplication premise

A program for each $m$ is a finite decision tree. Leaves copy operands. Arithmetic nodes append one register and charge one operation. Comparisons branch on inputs, saved values or constants. Division at zero in Lean denotes a guarded return of zero, realizable by a test before division. Program correctness and the field bound hold on every pair of real matrices of positive order. A multiplication bound initially valid only at sufficiently large orders extends to all positive orders by handling finitely many small orders explicitly and enlarging $D$. Zero-size inversions bypass multiplication.

`Program.test` charges zero. The premise bounds field operations, so it gives no bound on comparisons in an arbitrary supplied multiplication program. Scalar constants and the size-indexed programs are fixed independently of the input matrices. The formal family does not require a computable map generating programs from sizes or charge their compilation. A fixed ordinary multiplication algorithm provides the required arithmetic programs, and the solver invokes that same algorithm. The implication is uniform in the cost constants and solver construction. No inference of a uniform executable generator from an arbitrary nonuniform family is needed. For total-work interpretations charging all tests or uniform program generation one must impose the corresponding bound on the supplied multiplication routine too.

As a nonvacuity check, `Arithmetic.Example.cubic` generates two arithmetic gates per triple of indices, multiplying a matching entry pair and adding it to the appropriate output accumulator. It has no comparisons or guarded divisions. The proof works for any fixed ordering of the triples. A client below instantiates the principal theorem with this witness. This check supplies no evidence about the infimum of multiplication exponents and the main theorem uses no claim of attainment of that infimum.

## Sparse realization and scalar controls

The following distinctions matter because the Lean project uses real-valued mathematical functions and finite sets as denotations of data.

1. [`KE01.mv`](../lean/KE01/Kernel.lean) takes a canonical support, performs one product and one addition into a running sum for each stored coordinate, and costs $2N$ field operations. The same count holds for the transpose. Maintain both index orders by bucket scans. A zero-filled accumulator has length $n\le N$ by `Cubic.dim_le_nnz`. `encode` and `colsOf` denote the support. Recomputing them by checking all $n^2$ entries at each call would violate the implementation argument. Use the supplied coordinates, discard rounded zeros during the input pass, and reuse the surviving support lists. The transpose requires no new arithmetic values.
2. [`PackedOuter.hybrid`](../lean/KE01/PackedOuter.lean) sends $k\le\kappa$ to [residual-stopped CGLS](../lean/KE01/Baseline.lean). Here $k=0$, $n=1$, and arbitrarily loose bounds $\kappa\ge n$ are all covered. The implementation computes $A^\top b$, tests the physical residual at each stage, and takes at most $n$ CG steps. Each test costs $2N+5n+3$, each update $4N+12n+4$ with two guarded quotients. The analysis-only bound involving $\lceil\kappa\rceil$ never controls the run. The remaining branch pays $64N$ up front for the maximum-magnitude scan, reciprocal and common scaling of $A,b$. `normalizer` uses a supremum over all positions. Missing entries contribute zero, as checked by `Audit.normalize_sparse` below. Scanning the stored values suffices. A zero right hand side is harmless because the scale depends only on $A$.
3. Write $s=n^2/4^j$ and $L=10+j+\lceil\log_2(n/\varepsilon)\rceil$. Recompute these with $O(L)$ doublings, products and comparisons or update across trials. [`Cubic.doubling_spec`](../lean/KE01/Uniform.lean) characterizes the first doubling with $2^a\varepsilon\ge n$. [`Refine.rounds_le`](../lean/KE01/RefineScalar.lean) similarly characterizes the first $a$ satisfying $4^a l\ge b$. For the packed solver $l=1/(256\kappa^2)$ and $b=256$. The client below checks $a\le L+8$. The further `Nat.clog` for the binary depth uses a doubling counter, with depth at most $4L$ by `Doubling.levels_le`. No log, general root, real-to-integer conversion or floor oracle is needed. Cache the appropriate depth once per trial. The condition ratio in `Input.limit` is used only in a termination proof.
4. `PackedOuter.overhead` reserves the sketch setup, $(2L+1)d$ sketch bits at padded dimension $d$, $1000Ln$ power signs and $10000LN$ further slots. The last allowance is ample for the scalar loops above, sketch mask selection, checking nonzero lengths, residual comparisons and trial decisions. For example a full zero-vector check of every power direction costs at most $1000Ln$ coordinate comparisons, and testing all the words of length at most $2L$ costs at most $2Ld\le4LN$ bit tests. Ordinary index work in sparse operations and transforms can be done in linear time in the number of slots or output coordinates per pass, outside the field count. The order statistics represented by `orderEmbOfFin` and `orderIsoOfFin` refer to gathering and scattering a precomputed sorted list of retained indices. A single pass over the mask suffices.
5. Cache shared values. In particular evaluate `check` once, using the same candidate, residual bit, power decision and charge. Store all packed columns and the two sparse layouts at the end of setup. Treat `Pair.mat` and `Code.mat` as denotations of actions. Evaluating those matrix fields eagerly, enumerating the probability space, reevaluating a prepared callback on every invocation, or rerunning the program to read its cost field would implement a different process.

## Recount of the core

The Lean implementation is a variant of the paper's packed construction. I traced the variant directly instead of applying the manuscript's absolute-error argument to different code.

| Stage | What is computed and charged |
| --- | --- |
| Sparse rounding | [`Radix.integerize`](../lean/KE01/Radix.lean) and [`Radix.input`](../lean/KE01/PackedInput.lean) compute an integer $B$ and $C=2^{-(j+2)}B$ on existing support. The nearest-grid rule clips before signed rounding. Both grid endpoints are safe. Each stored value includes the quantizer, a zero check and rescaling. The halving loop is included once. The perturbation has squared norm at most $s/16$. |
| Signed digits | The digit bound is $M=2^P$ with radix $4M$. `packed` gives the leading coefficient weight one and later weights $(4M)^{-i}$. The entire lower tail has absolute value at most $1/3$. The half-shift search therefore returns the correct integral digit, including at $\pm M$. `splitBits` takes at most four slots per bit, `digit` at most $4P+12$, and `decode` at most $4P+15$ per output. Its last residual update is also paid. The generic real rounding allows ties and the proof only needs half a grid interval of error. |
| Two moments | `collect` builds one geometric vector of length $r$, applies the unnormalized signed Walsh sketch, then $z$ pairs of products by $B^\top,B$, then the opposite sketch. It decodes $r$ digits in each of $r$ outputs. The charge is $P+2+r+2c+4z\,\mathrm{nnz}(B)+P+r^2(4P+15)$ with $c=(L+1)d$. Here $P=10000L^2$ and $z\in\{20L,20L+1\}$. There is no intermediate decoding into a tall block. Only the final two integer moments need to fit the digit bound. |
| Filter normalization | Write $u=64\kappa^2s$, $R$ for the transposed unscaled Walsh sketch and $F=(CC^\top/(16u))^{10L}R$. The extra $16$ is part of the Lean construction. The moments use $BB^\top$ before rescaling. `small_formula` and `core_spec` give $K=u(I+F^\top F)+(C^\top F)^\top(C^\top F)$. Two collected moments, a dyadic scale, $20L$ scalar multiplications, five scalar slots and five slots per dense entry suffice. The possibly irrational $u$ only enters the combination after decoding. |
| Dense inversion | [`Fast.invert`](../lean/KE01/FastInverse.lean) pads to the next power of two by an identity block. Each internal node invokes two half-size inversions and six half-size square products. Its entrywise charge is four per position of a half-size block. The scalar base is one reciprocal. `core_positive`, `schur_pos` and `safePivots_padded` cover the positivity of pivots even on a failed sketch. With $d\le2n$ and $r=\min(d,10^{20}(k+1)L^8)$, the dimension never exceeds either cap. The setup bounds apply to this fixed padded width. |
| Prepared inverse | `prepare` quantizes the full $r$ by $r$ inverse once at scale $2^{10000L^2}$ and magnitude cap $2^{120L^2}$, then uses Horner evaluation on its transpose to store one field element per column. The digit exponent is $2L+2(120L^2+10000L^2+1)$. Each new rounded vector needs only a single dot product against the packed columns and one decoded vector. The dimension term in the width prevents carries from the dot product. `prepare_cost` bounds the setup by $10^5L^2(1+r^2)$ and `act_cost` the application by $10^5L^2(1+2r)$. |
| Inverse action | `correction` normalizes every input by its maximum absolute coordinate and restores that scale at output. The guarded zero case is included. The pair $J=C^\top F$ and its adjoint each cost at most $2\,\mathrm{nnz}(C)+10L(4\,\mathrm{nnz}(C)+n+2)+(L+1)d$. The remaining cost beyond both directions and the packed product is $7n+3$. `build_precision` compares the resulting nonlinear function to the exact preconditioner inverse for the same sketch on every vector, including vectors chosen adaptively. The error is at most $2^{-1000L}$ times the input norm. The application never calls the dense inverse construction again. |

## Fresh randomness, bias and conditioning

The [Walsh embedding](../lean/KE01/FastEmbed.lean) pads to the next power of two $d$. It draws a uniform sign vector of length $d$ and an independent mask. [`FastEmbed.setup_spec`](../lean/KE01/FastEmbedSetup.lean) computes the common inclusion exponent $e\le L$ using products and comparisons. Retain a coordinate exactly when an independent word of $2e$ bits is all zero. The probability is $4^{-e}$, including probability one for the empty word. [`PowerApply.draw_law`](../lean/KE01/PowerApplyBoost.lean) proves the pushforward of this complete tape. The client below verifies the trial-level pushforward with the fresh power signs and compares the bit count to the actual outer reserve. There is no rejection sampler.

The sketch width $r$ is a cap known before drawing. If too few coordinates are retained, the algorithm pads by zeros. If too many survive, `readRows` and `writeRows` implement zero. [`FastEmbed.missed_mass`](../lean/KE01/FastEmbed.lean) includes overflow among failures, with probability at most $1/(10^8 L^6)$ for the union of the bad sketch events. The high frame is defined from the rounded input before the random signs and mask. No conditioning on a favorable count is used to change the sampling law. Because the high frame need only obey a lower bound on its embedded norm and the operator norm is controlled on every outcome, the transform can remain unnormalized.

[`Packing.good_draw`](../lean/KE01/PackedTrial.lean) uses a high subspace of $CC^\top$ above $16u$ and an orthogonal complement with the corresponding weak upper bound. `PowerCore.frame` bounds its dimension by $k$ from the promised tail, rounded-input comparison and an identity second comparison. Equality at a threshold does not create a gap hypothesis. The frame, its rank and the bad set are proof objects. None is supplied to the solver. On a good draw, `PowerCore.terminal` bounds the rounded shifted form between $P$ and $113P$. The resulting interval for the preconditioned true system is $[1/(256\kappa^2),256]$, for $A^\top A+sI$ always and $A^\top A$ when the least squared singular value is at least $s$.

[`Doubling.energy`](../lean/KE01/Doubling.lean) and [`Doubling.reduction`](../lean/KE01/PackedSolve.lean) handle the deterministic, potentially biased rounding error with a worst-case pointwise bound. The proof does not ask repeated calls to the approximate inverse to be linear, unbiased, mutually independent or accurate merely on average. In particular the second solve in a doubled step receives an input determined by the first. The energy induction bounds errors on that actual argument. The shifted estimate is relative to each operand, so the matrix and right hand side can use the same normalizing scalar. The physical solve obtains a residual error bound directly in the normal-equation energy. This differs from the conventional proof using separate normalizations and an absolute perturbation budget.

Each reached trial independently draws all $1000L$ sign starts after fixing the sketch. [`RobustPower`](../lean/KE01/RobustPower.lean) uses the overlap probability $1/12$ for an ideal direction. Its nonlinear iteration-error bound transfers the certificate with slack. The power map is iterated $10L$ times, and the resulting failure to advance when necessary is at most $1/(10^8L^6)$. On any path, a continuation requires an observed nonzero vector with $\|Ay\|^2\le 4s\|y\|^2$. No sketch success is needed for this soundness implication. A failed power test at a valid stopping scale poses no additional risk because the candidate is checked directly. At each trial the mass of rejecting the solve and failing to advance is at most twice the allowance. `risk_bound` telescopes these losses using $1/(100(j+1))$. No independence of successive events conditioned on future success enters this argument.

## Cost aggregation and residual implementation risks

`Doubling.cost` bounds a depth-$i$ solve by $(2\cdot 2^i-1)(c_g+c_q+3n+3i+12)$ slots for per-call costs $c_g,c_q$. The shift recurrence can compute the weight at level $i$ by evaluating its scalar recurrence once and reusing its last value for the numerator and denominator. The $3i+12$ scalar reserve accommodates that schedule. Computing repeated textual occurrences independently would be unnecessary. The true operator $g$ is applied with its two sparse factors and a shift. `Doubling.levels_bound` gives $2^i\le409600L\kappa$, so the squared spectral condition ratio has not produced quadratic dependence on $\kappa$ in the solve count.

`PackedOuter.charge_bound` includes setup, random draws, the full power test, $A^\top b$, the physical solve, one residual product and its test even on a continuing path. Write $X=13[1+\log(n\kappa_2(A)/\varepsilon)]$. It bounds the entire trial by $10^{13}U X^{q_0+3}(N\kappa+k^\omega)$. Since $j+1\le L\le X$ on each reached trial, `paths` proves a budget of $(X-j)$ times that amount for the remaining trial tree. The prefix and the stopped CGLS branch fit the common envelope in `sparse_packed`. The core setup never occurs in the repeated-action charge.

I found no essential uncharged dense scan, dependence on spectral information in operational decisions, or conditional-success cost hidden on the failure branches under the above realization. The distinction between hand-annotated kernels and an automatically costed machine model is material. A generic `Work` record can pair an arbitrary result with zero. The assurance here comes from the concrete recurrences, their checked values and bounds, and a separate inspection of each annotation. The result does not establish the correctness of arbitrary `Work` records. The machine proof of the aggregate charge should not be presented as a verified implementation of array indexing, program generation, or the Lean compiler. In particular, evaluating every noncomputable definition literally is neither required nor justified.

## Independent client and checks

I re-elaborated [Resolution](../lean/KE01/Resolution.lean), built [ArithmeticExample](../lean/KE01/ArithmeticExample.lean) and checked the following external client. `Audit.tape`, `Audit.pushforward`, `Audit.normalize_sparse`, `Audit.clocks`, `Audit.cubic_client` and `KE01.sparse_outlier_deflation` each reported only `propext`, `Classical.choice` and `Quot.sound`. The examples are secondary checks. The cubic specialization shows that the program interface is inhabited and accepts arbitrary matrices, while the theorem with the general exponent is the one needed for KE-01.

Run from the project root with the pinned dependencies available.

```sh
lake build KE01.Resolution KE01.ArithmeticExample
lake env lean --stdin <<'LEAN'
import KE01.Resolution
import KE01.ArithmeticExample
noncomputable section
open Matrix Finset KE01 KE01.TracePower KE01.PowerApply
open scoped Classical
namespace Audit
variable {n k L : ℕ} {κ ε : ℝ}

theorem tape (p : Early.Params n) :
    bitCount n p.k p.L + 1000*p.L*n ≤ PackedOuter.overhead p := by
  have h (i : Fin (FastEmbed.order n)) : wordLengths n p.k p.L i ≤ p.L :=
    (depth_spec _ _).1
  have hb : bitCount n p.k p.L ≤ (2*p.L+1)*FastEmbed.order n := by
    unfold bitCount
    refine (Nat.add_le_add_left (sum_le_sum (fun i _ => Nat.mul_le_mul_left 2 (h i))) _).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    ring
  unfold PackedOuter.overhead
  omega

theorem pushforward (p : Early.Params n) (f : PackedOuter.Draw p → ℝ) :
    (PackedOuter.law p).avg f =
      ∑ w : Tape n p.k p.L, tapeMass w *
      (KE01.Stack.draws (1000*p.L) n).avg (fun z => f (draw w,z)) := by
  rw [PackedOuter.law, branch_avg]
  exact (draw_avg p.k p.L (fun y =>
    (KE01.Stack.draws (1000*p.L) n).avg (fun z => f (y,z)))).symm

theorem sparse_support (A : Mat n) :
    (∀ i j h, (encode A).value i j h ≠ 0) ∧ (encode A).entries = nnz A := by
  have h : ∀ i j h, (encode A).value i j h ≠ 0 := by
    intro i j h
    exact (mem_filter.mp h).2
  exact ⟨h, ((encode A).count h).symm.trans (by rw [encode_mat])⟩

theorem normalize_sparse (c : Coordinates n n) (hn : 0 < n) (t : ℝ) (ht : 0 ≤ t) :
    (normalizer c.mat hn)⁻¹ ≤ t ↔ ∀ i j h, |c.value i j h| ≤ t := by
  rw [normalizer,inv_inv]
  erw [Finset.sup'_le_iff]
  constructor
  · intro hb i j h
    simpa [Coordinates.mat,h] using
      hb (i,j) (mem_univ _)
  · rintro hb ⟨i,j⟩ _
    by_cases h : j ∈ c.slot i
    · simpa [Coordinates.mat,h] using hb i j h
    · simpa [Coordinates.mat,h] using ht

theorem clocks (p : Early.Params n) :
    Refine.rounds (Doubling.lo p.κ) 256 ≤ p.L + 8 := by
  obtain ⟨h1,h2⟩ := Doubling.ends p.d.bound
  rw [Refine.rounds_le h1 h2.le]
  have hk : p.κ ≤ 2^p.L := p.small.trans (by exact_mod_cast p.d.hkn.le.trans p.dim)
  have hh := pow_le_pow_left₀ (zero_le_one.trans p.d.bound) hk 2
  have hn := zero_lt_one.trans_le p.d.bound
  rw [Doubling.lo, ← mul_div_assoc, le_div_iff₀ (by positivity),pow_add,
    show (4:ℝ)^p.L = (2^p.L)^2 by rw [← pow_mul,mul_comm, pow_mul]; norm_num]
  linarith only [hh]

theorem cubic_client (A : Mat n) (b : Vec n) (hk : k < n) (ha : IsUnit A.det)
    (hκ : 1 ≤ κ) (ht : sv A k / sv A (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ r : Metered n,
      (99:ℝ)/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧
        norm₂ (A *ᵥ x - b) ≤ ε * norm₂ b) ∧
      r.Within (workConstant 3 2 *
        (1 + Real.log ((n:ℝ) * (sv A 0 / sv A (n-1)) / ε))^(logExponent 3) *
        ((nnz A:ℝ)*κ + (k:ℝ)^(3:ℝ))) := by
  obtain ⟨hc,hs⟩ := sparse_support A
  have H := sparse_outlier_deflation Arithmetic.Example.cubic (by norm_num)
    (encode A) hc b hk (by simpa using ha) hκ (by simpa using ht) he he'
  refine ⟨solveKE01 Arithmetic.Example.cubic (encode A) b hk (by simpa using ha) hκ (by simpa using ht) he he', ?_⟩
  simpa only [encode_mat,hs] using H.2

#print axioms tape
#print axioms pushforward
#print axioms normalize_sparse
#print axioms clocks
#print axioms cubic_client
#print axioms KE01.sparse_outlier_deflation
end Audit
LEAN
```
