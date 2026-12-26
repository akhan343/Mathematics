module
public import SP03.EscapeCeilGrid

/-! A finite quadratic test with enough precision to determine an entire
pole. Coefficients beyond the separating prefix serve only as witnesses. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil.Grid
open Matrix Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole
open SP03.Series.Jet SP03.Series.Jet.FiniteCore
set_option maxHeartbeats 1800000
variable {s k L N : ℕ} {d : I → ℂ} {V : M} {X Z : HF} {A : Fin L → M}

def velocityAt (s k : ℕ) (d : I → ℂ) (V : M) (i : Fin L) :=
  (if i.val = k then diagonal d else 0) + (if i.val = s+k then V else 0)

def rowAt (s k : ℕ) (d : I → ℂ) (V : M) (A : Fin L → M) (n : Fin L) :=
  (∑ i : Fin L, ∑ j : Fin L, if n.val = i.val + j.val then
    piece true (A i) (velocityAt s k d V i - A i) (A j) else 0)
    - if n.val = 2*k then std 4 ℂ else 0

def Equations (s k : ℕ) (d : I → ℂ) (V : M) (A : Fin L → M) :=
  ∀ n : Fin L, rowAt s k d V A n = 0

theorem poly_sub (s k : ℕ) (A B : Fin L → M) :
    polynomial s k (A-B) = polynomial s k A - polynomial s k B := by
  simp only [polynomial, Pi.sub_apply, mono_minus,Finset.sum_sub_distrib]

theorem poly_input (h : 0 < s) (l : s+k < L) (d : I → ℂ) (V : M) :
    polynomial s k (velocityAt (L:=L) s k d V) = ray d V := by
  have one (n : ℕ) (g : n < L) (B : M) :
      (∑ i : Fin L, mono (point s k i.val) (if i.val=n then B else 0)) =
      mono (point s k n) B := by
    rw [Finset.sum_eq_single (⟨n,g⟩ : Fin L)]
    · simp
    · intro i _ u
      rw [ite_eq_right (show i.val ≠ n from fun t => u (Fin.ext t)),mono_null]
    simp
  simp only [polynomial,velocityAt,mono_plus,Finset.sum_add_distrib]
  rw [one k (by omega),one (s+k) l,point,point,exponent,exponent,Nat.cast_add,
    add_sub_cancel_right,step_one h,sub_self,zero_mul]
  rfl

theorem coefficient (h : 0 < s) (l : s+k < L) (d : I → ℂ) (V : M) (A : Fin L → M)
    (r : ℚ) :
    part r (rightEqs (ray d V) (polynomial s k A)) =
      (∑ i : Fin L, ∑ j : Fin L, if r = point s (2*k) (i.val+j.val) then
        piece true (A i) (velocityAt s k d V i - A i) (A j) else 0)
        - if r=0 then std 4 ℂ else 0 := by
  have t : rightEqs (ray d V) (polynomial s k A) =
      (∑ i : Fin L, ∑ j : Fin L, mono (point s (2*k) (i.val+j.val))
        (piece true (A i) (velocityAt s k d V i - A i) (A j))) - std 4 F := by
    rw [← poly_input h l d V,rightEqs,residual,← poly_sub]
    change FiniteCore.form true (polynomial s k A) (polynomial s k A) - std 4 F +
      (_ + _) = _
    rw [polynomial,polynomial,ordinary_expand]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mono_piece,show point s k i.val + point s k j.val =
      point s (2*k) (i.val+j.val) by unfold point exponent; push_cast; ring]
    rfl
  rw [t,part_sub,std_const,show datum (std 4 ℂ) = mono 0 (std 4 ℂ) from rfl]
  simp only [part_sum,mono_part]

theorem check_iff (h : 0 < s) (l : s+k < L) :
    Equations s k d V A ↔ low (point s (2*k) L)
      (rightEqs (ray d V) (polynomial s k A)) := by
  have term (n : Fin L) :
      part (point s (2*k) n.val) (rightEqs (ray d V) (polynomial s k A)) =
      rowAt s k d V A n := by
    rw [coefficient h l,rowAt]
    simp only [point,exponent_eq (pos h),exponent_zero (pos h)]
  have lt (n : ℕ) : point s (2*k) n < point s (2*k) L ↔ n < L := by
    rw [point,point,exponent,exponent,mul_lt_mul_iff_left₀ (pos h),
      sub_lt_sub_iff_right,Nat.cast_lt]
  rw [low_iff]
  constructor
  · intro e r v
    by_cases m : ∃ n : Fin L, r = point s (2*k) n.val
    · obtain ⟨n,rfl⟩ := m
      rw [term,e n]
    have t (n : ℕ) : r ≠ point s (2*k) n := by
      intro w
      exact m ⟨⟨n,(lt n).mp (w ▸ v)⟩,w⟩
    have z : r ≠ 0 := by simpa [point,exponent] using t (2*k)
    rw [coefficient h l,ite_eq_right z,sub_zero]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right (t _)
  intro e n
  rw [← term]
  exact e _ ((lt _).mpr n.isLt)

theorem necessity (h : 0 < s) (l : s+k < L) (x : low (pole s k) X)
    (y : lattice s X) (c : critical (ray d V) X) : Equations s k d V (sample s k L X) := by
  let Z := polynomial s k (sample s k L X)
  have b : low (point s k L) (Z-X) := head_sample h x y L
  have z : low (pole s k) Z := poly_low h _ _
  have t : pole s k ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by simp) (pos h).le
  have u : low (pole s k) (ray d V) := (target_low d V zero_le_one).mono t
  have v := multiplier_low u z x b
  have g : low (pole s k + point s k L)
      ((Z-X) * std 4 F * Zᵀ + X * std 4 F * (Z-X)ᵀ) :=
    (by rw [add_comm]; exact (b.right jlow).mul z.tr : low (pole s k + point s k L)
      ((Z-X) * std 4 F * Zᵀ)) |>.add ((x.right jlow).mul b.tr)
  have y' := g.add (v.add v.tr)
  apply (check_iff h l).mpr
  change low (point s (2*k) L) (rightEqs (ray d V) Z)
  rw [show point s (2*k) L = pole s k + point s k L by
    unfold point exponent pole; push_cast; ring]
  have w := right_zero c
  rw [← sub_zero (rightEqs _ Z),← w]
  convert y' using 1
  simp only [rightEqs,transpose_sub,Matrix.sub_mul,Matrix.mul_sub]
  abel

#print axioms check_iff
#print axioms necessity

end SP03.Series.EscapeCeil.Grid
end
