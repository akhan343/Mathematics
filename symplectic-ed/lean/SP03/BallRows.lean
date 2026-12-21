module
public import SP03.BallNewton

/-! Split the alternating and symmetric rows. All tests are scalar real inequalities. -/
@[expose] public section
noncomputable section
namespace SP03.Ball
open Matrix Metric PrimeLift
variable {m : ℕ} {U X Y H : ComplexMat m} {x y : Coords m} {r a b : ℝ}
variable {B : Pre m} {η : ℝ}

abbrev Row (m : ℕ) := Bool × Entry m
abbrev Table (m : ℕ) := Matrix (Entry m) (Row m) ℂ

def split (A : ComplexMat m) : Row m → ℂ
  | (false,i,j) => (A i j - A j i)/2
  | (true,i,j) => (A i j + A j i)/2

def read (P : Table m) : Pre m where
  toFun M i := ∑ k, P i k * split M k
  map_add' M N := by
    funext i
    rw [Pi.add_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    rintro ⟨_|_,j,k⟩ _
    all_goals simp only [split,Matrix.add_apply]; ring
  map_smul' c M := by
    funext i
    rw [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    rintro ⟨_|_,j,k⟩ _
    all_goals simp only [split,Matrix.smul_apply,smul_eq_mul]; ring

def box (z : ℂ) : ℝ := |z.re|+|z.im|

theorem scalar_row {ι : Type} [Fintype ι] {p w : ι → ℂ} {c : ℝ}
    (h : ∑ k, box (p k) ≤ b) (n : 0≤c) (t : ∀ k, ‖w k‖ ≤ c) :
    ‖∑ k, p k*w k‖ ≤ b*c := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h n))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Complex.norm_le_abs_re_add_abs_im _) (t k) (norm_nonneg _)
    (by unfold box; positivity)

theorem split_rows {P : Table m} (n : 0≤b) (v : ∀ i, ∑ j, box (P i j)≤b) :
    Bound (read P) b := by
  intro A S t u c k f g
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg n k)).mpr
  intro i
  refine scalar_row (p:=P i) (w:=split (A+S)) (v i) k ?_
  rintro ⟨r,j,l⟩
  have e : A l j= -A j l := congrArg (fun M => M j l) t
  have d : S l j=S j l := congrArg (fun M => M j l) u
  cases r
  · have h : split (A+S) (false,j,l)=A j l := by
      simp only [split,Matrix.add_apply,e,d]; ring
    rw [h]; exact f j l
  · have h : split (A+S) (true,j,l)=S j l := by
      simp only [split,Matrix.add_apply,e,d]; ring
    rw [h]; exact g j l


def errorMap (B : Pre m) (U X : ComplexMat m) : Pre m where
  toFun H := flat H-B (PrimeLift.slope U X H)
  map_add' H K := by
    change flat (H+K)-B (op U X (H+K))=_-B (op U X H) + (_-B (op U X K))
    rw [flat_add,map_add,map_add]
    abel
  map_smul' c H := by
    change flat (c • H)-B (op U X (c • H))=c • (flat H-B (op U X H))
    rw [flat_smul,map_smul,map_smul,smul_sub]

def unit (j : Entry m) : ComplexMat m := Matrix.single j.1 j.2 1

theorem recover (H : ComplexMat m) : H=∑ k, flat H k • unit k := by
  ext i j
  rw [Matrix.sum_apply]
  refine Eq.trans ?_ (Finset.sum_eq_single (i,j) ?_ ?_).symm
  · simp [unit,flat]
  · rintro ⟨k,l⟩ _ h
    have t : ¬(k=i ∧ l=j) := fun s => h (Prod.ext s.1 s.2)
    simp [unit,t]
  · simp

theorem rows_linear (L : Pre m) (ha : 0≤a)
    (w : ∀ i, ∑ j, box (L (unit j) i) ≤ a) (H : ComplexMat m) :
    ‖L H‖ ≤ a*‖flat H‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg ha (norm_nonneg _))).mpr
  intro i
  have e : L H i=∑ j, L (unit j) i*flat H j := by
    conv_lhs => rw [recover H]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [e]
  exact scalar_row (w i) (norm_nonneg _) (norm_le_pi_norm _)

end SP03.Ball
end
