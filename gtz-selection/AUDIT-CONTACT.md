# Audit of the rank-three contact arguments

On 2026-12-26 a separate GPT-6 agent in OpenAI Codex reviewed
[curvature.tex](curvature.tex), [kkt.tex](kkt.tex) and
[sevenstress.tex](sevenstress.tex), including the strict trace argument.
This was an independent reading of the conventional proofs. It supplies
neither human verification nor a Lean check of the complete arguments.

**Finding.** I found no logical gap under the stated minimization hypotheses.
The first conclusion is conditional on a real rank-three failure. For the
seven-contact arguments one fixes a mass minimizer with the fewest contacts
among all mass minimizers and assumes that count is seven. The two strict
trace inequalities are necessary. Their incompatibility remains open.

## Feasibility and reduction

- The closed condition excludes positive definite differences. A contact
  is a singular positive semidefinite difference. Every other triple
  has a strictly negative test that persists under small perturbations.
  A strict failure for the original weak selection inequality permits
  decreasing the masses before minimizing. This provides the slack below
  one needed to perturb all the weights.
- After deleting a zero weight, the other five rows span dimension two
  or three. Increasing their weights gives strict domination on that
  span by the rank-two or complementary selection bound. In dimension
  two its difference has kernel the orthogonal line. Adding the deleted
  row kills that kernel, so the full difference is positive definite.
- The rigidity and separation arguments in [bounded.tex](bounded.tex)
  give a basis of row outer products and unit-row coordinates. This
  makes the trace equal the mass locally. When contact probes annihilate
  a symmetric variation, cone membership makes it traceless. At the
  perturbed minimizer every surviving probe is killed by the variation.
  Cone membership there makes these survivors span the vector space.
  This proves spanning of the original probe outer products even with
  multiple null directions.

## Variations and dimensions

- With six contacts the probes determine the target uniquely. The
  positive row eigenvalues require three incidences per row, exhausting
  all eighteen. In the coordinate variation the terms off the incidence
  sets contribute to the numerator. Including these terms cancels the
  linear coefficient. Equality for every coordinate would make each
  unit probe supported on one coordinate, since any four columns span.
  Coverage then gives mass three.
- The complementary signature calculation works for singular restrictions
  by the contraction graph description. In the seven-contact case the
  six-by-seven matrix of combined probes has rank six. A differential
  dependence therefore makes all participating primal probes parallel.
  Spanning of the six-dimensional symmetric space permits only a pair.
  On a differing row the vanishing evaluations contradict positive tangent
  spanning on the side with exactly three incidences. This independence
  justifies the unrestricted order-two correction, including when one
  multiplier initially vanishes. In the nullity argument the kernel of
  the positive functional on symmetric two-by-two matrices has dimension
  two and contains no nonzero rank-one element.
- For the paired tangent calculation the 39 variables have 42 scalar
  outputs. The 12 nonzero block functionals are independent by disjoint
  support. The six pair differences and the sum on one side give seven
  independent relations on the outputs. Each target solvability condition
  costs at most one dimension since its evaluation matrix has rank six
  in seven outputs. This leaves at least two dimensions. The two mixed
  terms have equal sign, so this calculation gives a necessary positivity
  condition.

## Dilation and strict trace

The ten dilation parameters lose at most three dimensions from the six
image constraints and one from target solvability. The projection error
has order two and its square has order four. It is supported on the mask
and killed by the perturbed frame. Expanding the inverse Gram matrix
gives the quadratic coefficient $-\mathcal N(f)-(g-h)^\top H_A(g-h)$.
Thus projection to $f$ is injective on this space and the positive index
is at most one. The common kernel of the six product rows contains the
constants and has dimension at least two. There the only zeros of the
form are the constants by the simultaneous parallelism argument. This
forces rank five and positive index one.

If the form were positive semidefinite, equality through second order
would hold in every projected Cauchy–Schwarz estimate. Each of the three
size-four masks failing injectivity on the complementary side would yield
a dependence among the complementary outer products. All such dependences
would be proportional, yet the intersection of the masks contains at most
one contact. Hence one mask is injective. For that mask the unrestricted
map $f\mapsto B^\top a_i$ has rank three by complementary tangent spanning
and stationarity. Restriction to the projected parameter space leaves rank
at least two, contrary to the line constraint from equality. A negative
eigenvalue therefore survives positive diagonal normalization, making the
trace strictly less than one on each side.
