module

public import RA17.Six.Minor

/-!
# The four complex antilinear parameters

The skew and symmetric parts encode a projective binary condition. We check
the principal minors algebraically, using cyclic symmetry and three charts.
-/
@[expose] public section
noncomputable section

namespace RA17.Six
open Matrix Complex

def antilin (x y z t : ℂ) : CMat :=
  !![ 2*I*(2*x-y-z-2*t),     -z+2*I*(x+y-t),       y+2*I*(z+x-t);
        z+2*I*(x+y-t),     2*I*(2*y-z-x-2*t),     -x+2*I*(y+z-t);
       -y+2*I*(z+x-t),       x+2*I*(y+z-t),     2*I*(2*z-x-y-2*t)]

def block (x y z t : ℂ) : Pair :=
  !![ 2*I*(2*y-z-x-2*t),     -x+2*I*(y+z-t);
        x+2*I*(y+z-t),     2*I*(2*z-x-y-2*t)]

lemma principal12 (x y z t : ℂ) : principal (antilin x y z t) 1 2 = block x y z t := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma principal20 (x y z t : ℂ) : principal (antilin x y z t) 2 0 = block y z x t := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma principal01 (x y z t : ℂ) : principal (antilin x y z t) 0 1 = block z x y t := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

variable {x y z t : ℂ} {v : CVec}

/-- The skew part has kernel along the parameter vector. -/
lemma along (h : antilin x y z t *ᵥ v = 0) (h' : (antilin x y z t)ᵀ *ᵥ v = 0)
    (hv : v ≠ 0) : antilin x y z t *ᵥ ![x,y,z] = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have g0 := congrFun h' 0
  have g1 := congrFun h' 1
  have g2 := congrFun h' 2
  simp [antilin,mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1 h2 g0 g1 g2
  have a : y*v 2 = z*v 1 := by linear_combination (h0-g0)/2
  have b : z*v 0 = x*v 2 := by linear_combination (h1-g1)/2
  have c : x*v 1 = y*v 0 := by linear_combination (h2-g2)/2
  let w : CVec := ![x,y,z]
  have he (i j : Fin 3) : w i * v j = v i * w j := by
    fin_cases i <;> fin_cases j <;> simp [w] <;> first
      | ring1
      | linear_combination a
      | linear_combination -a
      | linear_combination b
      | linear_combination -b
      | linear_combination c
      | linear_combination -c
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  have hw : w = (w i / v i) • v := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,he i j,mul_comm]
  change antilin x y z t *ᵥ w = 0
  rw [hw,mulVec_smul,h,smul_zero]

/-- Invert the fixed matrix I+11ᵀ in the equation for the symmetric part. -/
lemma binary (h : antilin x y z t *ᵥ ![x,y,z] = 0) :
    (x = 0 ∨ x = t) ∧ (y = 0 ∨ y = t) ∧ (z = 0 ∨ z = t) := by
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  simp [antilin,mulVec,dotProduct,Fin.sum_univ_succ] at a b c
  have hx : I * (x * (x-t)) = 0 := by linear_combination (3*a-b-c)/8
  have hy : I * (y * (y-t)) = 0 := by linear_combination (3*b-c-a)/8
  have hz : I * (z * (z-t)) = 0 := by linear_combination (3*c-a-b)/8
  simpa [I_ne_zero, sub_eq_zero] using And.intro hx (And.intro hy hz)

lemma scalar_zero (h : antilin 0 0 0 t *ᵥ v = 0) (hv : v ≠ 0) : t = 0 := by
  by_contra ht
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  simp [antilin,mulVec,dotProduct,Fin.sum_univ_succ] at a b c
  have h0 : I * t * v 0 = 0 := by linear_combination (b+c-3*a)/8
  have h1 : I * t * v 1 = 0 := by linear_combination (c+a-3*b)/8
  have h2 : I * t * v 2 = 0 := by linear_combination (a+b-3*c)/8
  simp [I_ne_zero,ht] at h0 h1 h2
  apply hv
  funext i
  fin_cases i <;> assumption

/-- The three possible nonzero determinant coefficients are −31, −15 and −11. -/
lemma block_chart (hx : x = 0 ∨ x = t) (hy : y = 0 ∨ y = t) (hz : z = 0 ∨ z = t)
    (hn : x = 0 → y = 0 → z = 0 → t = 0) :
    Chart (block x y z t) ∧ ((block x y z t).det = 0 → x = 0) := by
  have e : (block x y z t).det = x^2 - 4*((2*y-z-x-2*t)*(2*z-x-y-2*t)-(y+z-t)^2) := by
    simp [block,det_fin_two]
    linear_combination 4*((2*y-z-x-2*t)*(2*z-x-y-2*t)-(y+z-t)^2) * I_sq
  have s : skew (block x y z t) = 2*(-x) := by simp [block,skew]; ring
  rcases hx with rfl|rfl
  · refine ⟨Or.inl ?_,fun _ => rfl⟩
    rw [e]
    rcases hy with rfl|hy <;> rcases hz with rfl|hz
    · rw [hn rfl rfl rfl]; ring
    · rw [hz]; ring
    · rw [hy]; ring
    · rw [hy,hz]; ring
  · have hd : ∃ d : ℝ, 0 < d ∧ (block x y z x).det = -(d:ℂ)*(-x)^2 := by
      rw [e]
      rcases hy with hy|hy <;> rcases hz with hz|hz <;> rw [hy,hz]
      · exact ⟨31, by norm_num, by push_cast; ring⟩
      · exact ⟨15, by norm_num, by push_cast; ring⟩
      · exact ⟨15, by norm_num, by push_cast; ring⟩
      · exact ⟨11, by norm_num, by push_cast; ring⟩
    obtain ⟨d,hd,he⟩ := hd
    exact ⟨Or.inr ⟨-x,d,hd,s,he⟩, by simp [he,hd.ne']⟩

#print axioms binary
#print axioms block_chart

end RA17.Six
