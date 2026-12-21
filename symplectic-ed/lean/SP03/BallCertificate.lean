module
public import SP03.BallRows
public import SP03.OddAll

/-! Real scalar tests for certified simple complex roots. The arrays of dyadic inputs still require verification. -/
@[expose] public section
noncomputable section
namespace SP03.Ball
open Matrix Metric PrimeLift
variable {m : ℕ} {U X Y H : ComplexMat m} {x y : Coords m} {r a b : ℝ}
variable {B : Pre m} {η : ℝ}

structure Record (m : ℕ) where
  center : Coords m
  radius : ℝ
  table : Table m
  η : ℝ
  a : ℝ
  b : ℝ

namespace Record
variable (p : Record m)
def Checks (U : ComplexMat m) : Prop :=
  0≤p.radius ∧ 0≤p.η ∧ 0≤p.a ∧ 0≤p.b ∧
  (∀ i, ∑ j, box (p.table i j)≤p.b) ∧
  (∀ i, box (read p.table (eqs U (matrixOf p.center)) i) ≤ p.η) ∧
  (∀ i, ∑ j, box (errorMap (read p.table) U (matrixOf p.center) (unit j) i) ≤ p.a) ∧
  p.η+p.a*p.radius+8*m*p.b*p.radius^2/2<p.radius ∧ p.a+8*m*p.b*p.radius<1

theorem sound (v : p.Checks U) :
    valid U p.center p.radius (read p.table) p.η p.a p.b := by
  obtain ⟨g,n,t,z,u,l,d,o,w⟩ := v
  refine ⟨g,t,z,split_rows z u,?_,rows_linear _ t d,o,w⟩
  exact (pi_norm_le_iff_of_nonneg n).mpr fun i =>
    (Complex.norm_le_abs_re_add_abs_im _).trans (l i)

theorem isolated (v : p.Checks U) :
    (∃! y, y ∈ closedBall p.center p.radius ∧ critical U (matrixOf y)) ∧
      ∀ y ∈ closedBall p.center p.radius, Function.Injective (linOp U (matrixOf y)) :=
  ⟨unique (p.sound v),fun _ h => regular (p.sound v) h⟩

def Apart (q : Record m) :=
  ∃ i, p.radius+q.radius < |(p.center i-q.center i).re| ∨
    p.radius+q.radius < |(p.center i-q.center i).im|

theorem gap {q : Record m} (t : p.Apart q) :
    p.radius+q.radius<dist p.center q.center := by
  obtain ⟨i,h⟩ := t
  rw [dist_eq_norm_sub]
  refine lt_of_lt_of_le ?_ (norm_le_pi_norm (p.center-q.center) i)
  exact h.elim (fun v => v.trans_le (Complex.abs_re_le_norm _))
    (fun v => v.trans_le (Complex.abs_im_le_norm _))

end Record

def Checked {k : ℕ} (U : ComplexMat m) (p : Fin k → Record m) :=
  (∀ i, (p i).Checks U) ∧ ∀ i j, i≠j → (p i).Apart (p j)

theorem lower {k : ℕ} {p : Fin k → Record m} (t : Checked U p) :
    k ≤ edDegree m := by
  choose y u _ using fun i => ((p i).isolated (t.1 i)).1
  have inj := separated (fun i => (p i).center) y (fun i => (p i).radius)
    (fun i => (u i).1) (fun i j h => (p i).gap (t.2 i j h))
  exact regular_lower U (fun i => matrixOf (y i))
    (matrixOf_inj.comp inj) (fun i => (u i).2)
    (fun i => regular_of_surj (LinearMap.surjective_of_injective
      (((p i).isolated (t.1 i)).2 _ (u i).1)))

theorem odd_lower {k : ℕ} {p : Fin k → Record 4} {V : ComplexMat 4}
    (t : Checked V p) {w : Odd.Recursion.Weights 3} (i : AlgebraicIndependent ℚ w) :
    k ≤ 2176 + 2*Odd.Recursion.remainder w := by
  have d := Odd.Recursion.degree i
  rw [show 3+1=4 by decide,Triple.Triangle.ed_three] at d
  have v := lower t
  omega

end SP03.Ball
end
