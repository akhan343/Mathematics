module
public import SP03.BallCertificate

/-! Clearing the four positive denominators in the dyadic verification inequalities. -/
@[expose] public section
noncomputable section
namespace SP03.Ball
open Matrix Metric PrimeLift
variable {m : ℕ} {U X Y H : ComplexMat m} {x y : Coords m} {r a b : ℝ}
variable {B : Pre m} {η : ℝ}

theorem cleared {d e D : ℝ} (hd : 0<d) (he : 0<e) (hD : 0<D) (m : ℕ) :
    (η/(e*d^2)+a/(e*d)*(1/D)+8*m*(b/e)*(1/D)^2/2 < 1/D ∧
      a/(e*d)+8*m*(b/e)*(1/D)<1) ↔
    (2*η*D^2+2*a*d*D+8*m*b*d^2<2*e*d^2*D ∧ a*D+8*m*b*d<e*d*D) := by
  have u : 0<2*e*d^2*D^2 := by positivity
  have v : 0<e*d*D := by positivity
  constructor
  · rintro ⟨c,k⟩
    constructor
    · have t := (mul_lt_mul_iff_right₀ u).mpr c
      field_simp at t
      linarith only [t]
    · have t := (mul_lt_mul_iff_right₀ v).mpr k
      field_simp at t
      linarith only [t]
  · rintro ⟨c,k⟩
    constructor
    · field_simp
      linarith only [c]
    · field_simp
      linarith only [k]

structure Scale where
  data : ℕ
  inverse : ℕ
  radius : ℕ
  residual : ℕ
  defect : ℕ
  rows : ℕ

def Scale.pass (s : Scale) (m : ℕ) :=
  0<s.data ∧ 0<s.inverse ∧ 0<s.radius ∧
    2*s.residual*s.radius^2 + 2*s.defect*s.data*s.radius + 8*m*s.rows*s.data^2 <
      2*s.inverse*s.data^2*s.radius ∧
    s.defect*s.radius+8*m*s.rows*s.data<s.inverse*s.data*s.radius

def Scale.record (s : Scale) (x : Coords m) (P : Table m) : Record m :=
  ⟨x,1/(s.radius:ℝ),P,(s.residual:ℝ)/(s.inverse*(s.data:ℝ)^2),
    (s.defect:ℝ)/(s.inverse*(s.data:ℝ)),(s.rows:ℝ)/s.inverse⟩

theorem Scale.sufficient (s : Scale) {P : Table m} (v : s.pass m)
    (h : ∀ i, (∑ j, box (P i j))*(s.inverse:ℝ)≤s.rows)
    (u : ∀ i, box (read P (eqs U (matrixOf x)) i)*(s.inverse*(s.data:ℝ)^2)≤s.residual)
    (w : ∀ i, (∑ j, box (errorMap (read P) U (matrixOf x) (unit j) i))*
      (s.inverse*(s.data:ℝ))≤s.defect) : (s.record x P).Checks U := by
  obtain ⟨d,e,k,t,j⟩ := v
  have l : 0<(s.inverse:ℝ) := by exact_mod_cast e
  have a : 0<(s.data:ℝ) := by exact_mod_cast d
  have r : 0<(s.radius:ℝ) := by exact_mod_cast k
  refine ⟨by dsimp [record]; positivity, by dsimp [record]; positivity,
    by dsimp [record]; positivity, by dsimp [record]; positivity,
    fun i => (le_div_iff₀ l).mpr (h i),
    fun i => (le_div_iff₀ (show 0<s.inverse*(s.data:ℝ)^2 by positivity)).mpr (u i),
    fun i => (le_div_iff₀ (show 0<s.inverse*(s.data:ℝ) by positivity)).mpr (w i),?_⟩
  apply (cleared a l r m).mpr
  constructor
  · exact_mod_cast t
  · exact_mod_cast j

end SP03.Ball
end
