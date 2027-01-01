# Single-row experiments

The exact search in [row.py](row.py) checks all 10,125 matrices in a small structured box. Its [output](../logs/row.txt) includes three hits, one with common denominator seven in the multiplier and addition. The box was chosen after a larger exploratory search. It has no significance for minimality.

Write p(z) for det(zI+A) and q(z) for the polynomial after deleting the final coordinate. Multiplying the final row by t and adding u to the last diagonal entry changes the polynomial to

    t p(z) + ((1−t) z + u) q(z).

For a positive integer y, put h = p(iy)/q(iy). If Re h < 0 and 0 < Im h < y, take t = y/(y−Im h) and u = −t Re h. The new polynomial vanishes at iy. For the selected example p(2i) = −771+84i and q(2i) = 214+166i. The program expresses these comparisons without division, reduces the rational inputs, and checks the new polynomial separately by permutation expansion. Lean verifies all minors using the proof template from [generate.py](../checks/generate.py) and directly substitutes the scaled matrix into the complex characteristic determinant.

## Origin of the small search box

* A numerical search first targeted the last diagonal entry of the inverse of I+X² for X=(I−A)(I+A)⁻¹. Equivalently it targeted a negative leading minor of order n−1 of I+X². The identity (I+X²)⁻¹ = I/2 + A(I+A²)⁻¹ links this to the test at y=1. The search used SciPy L-BFGS-B and the minor loss in [search.py](search.py), in orders 3 through 5, seeds starting from 0. The starting matrix was a uniform multiple in [.5,1.4] of the identity plus independent normal entries of standard deviation .7. The leading block size was a uniform integer in [1,n−1]. At each stage the objective added half the squared positive part of the selected determinant plus the margin, and a squared Frobenius penalty. The successive margin and penalty pairs were (.05,1e−5), (.005,1e−8). The solver used ftol 1e−15, gtol 1e−10, maxiter 300 and maxcor 30. Seed 9 in order five led to a candidate.
* A second optimization used the two positive parts Re h + margin and Im h − 1 + margin, adding half the sum of their squares to the same minor loss. An entrywise sum of sqrt(entry² + 1e−5) replaced the Frobenius penalty. Margins were .005, .02, .05, .1, .16, .08, .04, .02, .01. At each margin the successive penalties were its square times .0001, .002, .02 and .1. This stage used maxiter 1700 and maxcor 40. Rounding at scales 1 through 109 and perturbed rounding at scales 1 through 29 using normal noise of standard deviation .45 and seed 0 produced an integer seed.
* An exploratory C++ integer search with mt19937 seed 333 reduced the sum of absolute entries plus three times the number of nonzeros. It randomly changed a few entries per proposal and occasionally accepted a worse score, testing integer y from 1 through 30. An isolated coordinate appeared and could be dropped. The resulting four rows were (2,−5,3,3), (24,2,−1,42), (−1,3,2,−2) and (48,3,−2,84). Further search varied the nearly proportional second and fourth rows together, also rewarding small denominators. This motivated sampling the last diagonal near the ratio of products of the three other large entries. The exact search above recovers the chosen example without any intermediate numerical assumptions.

## Two multipliers

Run `python3 discovery/two_rows.py` to replay [these checks](../logs/two_rows.txt). For the four-dimensional example in the original diagonal-scaling test, a grid search over two row indices and 120 log-spaced multipliers per index between 10⁻⁶ and 10⁶ showed a negative real part when the first multiplier was approximately 0.28 and the fourth large. Rounding the first to 1/4 and checking the fourth along a geometric series gave 4000. The translated quartic test changes sign between translations 0 and 1. Lean constructs a root with strictly positive real part for the reflected polynomial.

For the five-dimensional iterated-deletion example A, decreasing the last two row multipliers exposes the unstable leading cubic. Taking the adjugate B suggested the inverse scaling problem. For D = diag(1,1,1,x,y) and d = det A = 10074,

    d det(zI + DB) = z⁵ xy det((d/z)I + D⁻¹A).

This follows by multiplying zI + DB on the right by A. Search over frequencies near d/7.77 with positive x and y produces a convenient integral frequency 1296. Expand the real and imaginary parts of det(1296i I + DB) as b(x)y−a(x) and c(x)−e(x)y, respectively. These four functions are affine. The polynomial bc−ea has opposite signs at 113 and 114, and a>b>0 throughout the interval by the endpoint inequalities. At a zero x, take y=a(x)/b(x). This gives an eigenvalue −1296i with both multipliers strictly greater than one. The reciprocal multipliers on A give an eigenvalue 1679i/216 with both strictly below one. Lean checks both determinants directly.
