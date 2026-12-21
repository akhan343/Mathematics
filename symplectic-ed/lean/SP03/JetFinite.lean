module
public import SP03.JetCritical

/-! A finite convolution test for rationally spaced Laurent series in the
original symplectic critical equations. Both form orientations use the same finite convolution. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.FiniteCore
open Matrix
set_option maxHeartbeats 2000000

abbrev Index (right : Bool) (s k : ℕ) := Fin (s + (if right then 3*k else 5*k) + 1)
def exponent (a : ℚ) (k n : ℕ) := ((n:ℚ) - k)*a

variable {m : ℕ}

def series (right : Bool) (a : ℚ) (s k : ℕ) (A : Index right s k → ComplexMat m) : Mat m F :=
  ∑ i, mono (exponent a k i.val) (A i)

def input (right : Bool) (s k : ℕ) (D V : ComplexMat m) (i : Index right s k) : ComplexMat m :=
  (if i.val = k then D else 0) + (if i.val = s+k then V else 0)

def form {L : Type} [Field L] (right : Bool) (X Y : Mat m L) : Mat m L :=
  if right then X * std m L * Yᵀ else Xᵀ * std m L * Y

/-- Contribution to the square system from the ordered pair (i,j).
B denotes the coefficient of U-X at the first index. -/
def piece (right : Bool) (X B Y : ComplexMat m) : ComplexMat m :=
  let T := Bᵀ * Y * std m ℂ
  form right X Y + (T + Tᵀ)

def row (right : Bool) (s k : ℕ) (D V : ComplexMat m) (A : Index right s k → ComplexMat m)
    (n : Index right s k) : ComplexMat m :=
  (∑ i : Index right s k, if h : i.val ≤ n.val then
    piece right (A i) (input right s k D V i - A i) (A ⟨n.val-i.val,by omega⟩)
    else 0) - if n.val = 2*k then std m ℂ else 0

def check (right : Bool) (s k : ℕ) (D V : ComplexMat m) (A : Index right s k → ComplexMat m) :=
  ∀ n : Index right s k, row right s k D V A n = 0

def system (right : Bool) (U X : Mat m F) : Mat m F :=
  form right X X - std m F + (residual U X + (residual U X)ᵀ)

def threshold (right : Bool) (s k : ℕ) (a : ℚ) :=
  ((s:ℚ) + (if right then (k:ℚ) else 3*k) + 1)*a

variable {right : Bool} {a r : ℚ} {s k : ℕ} {D V : ComplexMat m} {A : Index right s k → ComplexMat m}

theorem mono_prod (p q : ℚ) (X Y : ComplexMat m) :
    mono p X * mono q Y = mono (p+q) (X*Y) := by
  ext i j t
  simp only [mono,Matrix.mul_apply,Matrix.map_apply,HahnSeries.single_mul_single,
    HahnSeries.coeff_sum,HahnSeries.coeff_single]
  split <;> simp_all

theorem mono_trans (p : ℚ) (X : ComplexMat m) : (mono p X)ᵀ = mono p Xᵀ := rfl
theorem mono_plus (p : ℚ) (X Y : ComplexMat m) :
    mono p (X+Y) = mono p X + mono p Y := Matrix.map_add _ (HahnSeries.single_add p) _ _
theorem mono_minus (p : ℚ) (X Y : ComplexMat m) :
    mono p (X-Y) = mono p X - mono p Y := Matrix.map_sub _ (HahnSeries.single_sub p) _ _
theorem mono_null (p : ℚ) : mono p (0 : ComplexMat m) = 0 :=
  Matrix.ext fun _ _ => HahnSeries.single_eq_zero

theorem mono_part (p q : ℚ) (X : ComplexMat m) :
    part p (mono q X) = if p=q then X else 0 := by
  ext i j
  simp only [part,mono,of_apply,Matrix.map_apply,HahnSeries.coeff_single]
  split <;> rfl

theorem part_sum {ι : Type} [Fintype ι] (p : ℚ) (Y : ι → Mat m F) :
    part p (∑ i, Y i) = ∑ i, part p (Y i) := by
  ext i j
  simp only [part,of_apply,Matrix.sum_apply,HahnSeries.coeff_sum]

theorem series_add (right : Bool) (a : ℚ) (s k : ℕ) (A B : Index right s k → ComplexMat m) :
    series right a s k (A+B) = series right a s k A + series right a s k B := by
  simp only [series,Pi.add_apply,mono_plus,Finset.sum_add_distrib]

theorem series_sub (right : Bool) (a : ℚ) (s k : ℕ) (A B : Index right s k → ComplexMat m) :
    series right a s k (A-B) = series right a s k A - series right a s k B := by
  simp only [series,Pi.sub_apply,mono_minus,Finset.sum_sub_distrib]

theorem impulse (right : Bool) (a : ℚ) (s k : ℕ) (n : ℕ) (hn : n < s+(if right then 3*k else 5*k)+1) (B : ComplexMat m) :
    series right a s k (fun i => if i.val = n then B else 0) = mono (exponent a k n) B := by
  rw [series,Finset.sum_eq_single (⟨n,hn⟩ : Index right s k)]
  · simp
  · intro i _ h
    rw [ite_eq_right (show i.val ≠ n from fun u => h (Fin.ext u)),mono_null]
  · simp

theorem series_input (right : Bool) (a : ℚ) (s k : ℕ) (D V : ComplexMat m) :
    series right a s k (input right s k D V) = datum D + mono (s*a) V := by
  have e : input right s k D V = (fun (i : Index right s k) => if i.val = k then D else 0) +
      (fun (i : Index right s k) => if i.val = s+k then V else 0) := rfl
  rw [e,series_add,impulse _ _ _ _ _ (by split <;> omega),impulse _ _ _ _ _ (by split <;> omega)]
  simp [exponent]
  rfl

theorem series_low (ha : 0 < a) (A : Index right s k → ComplexMat m) :
    low (-(k:ℚ)*a) (series right a s k A) := by
  apply low_iff.mpr
  intro t h
  rw [series,part_sum]
  apply Finset.sum_eq_zero
  intro i _
  have w : -(k:ℚ)*a ≤ exponent a k i.val :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℚ) i.val]) ha.le
  exact low_iff.mp (mono_low _ _) _ (h.trans_le w)

theorem series_head (ha : 0 < a) (A : Index right s k → ComplexMat m) :
    part (-(k:ℚ)*a) (series right a s k A) = A 0 := by
  rw [series,part_sum,Finset.sum_eq_single (0 : Index right s k)]
  · simp [exponent]
  · intro i _ h
    rw [mono_part,ite_eq_right]
    intro e
    have w := mul_right_cancel₀ ha.ne' e
    have t : (i.val:ℚ) = 0 := by unfold exponent at e; linarith
    exact h (Fin.ext (by change i.val = 0; exact_mod_cast t))
  · simp


theorem ordinary_expand (right : Bool) {ι : Type} [Fintype ι] (X B : ι → Mat m F) :
    form right (∑ i, X i) (∑ j, X j) - std m F +
      (((∑ i, B i)ᵀ * ∑ j, X j) * std m F + (((∑ i, B i)ᵀ * ∑ j, X j) * std m F)ᵀ) =
    (∑ i, ∑ j, (form right (X i) (X j) +
        ((B i)ᵀ * X j * std m F + ((B i)ᵀ * X j * std m F)ᵀ))) - std m F := by
  cases right <;> simp only [form,Bool.false_eq_true,ite_false,ite_true] <;>
    rw [transpose_sum,transpose_sum,Matrix.sum_mul,Matrix.sum_mul,Matrix.sum_mul] <;>
    simp only [Matrix.mul_sum,Matrix.sum_mul,transpose_sum,Finset.sum_add_distrib] <;> abel

theorem mono_piece (right : Bool) (p q : ℚ) (X B Y : ComplexMat m) :
    form right (mono p X) (mono q Y) +
      ((mono p B)ᵀ * mono q Y * std m F + ((mono p B)ᵀ * mono q Y * std m F)ᵀ) =
    mono (p+q) (piece right X B Y) := by
  cases right <;> simp only [piece,form,Bool.false_eq_true,ite_true,ite_false]
  all_goals rw [std_const,show datum (std m ℂ) = mono 0 (std m ℂ) from rfl]
  all_goals simp only [mono_trans,mono_prod,add_zero,mono_plus]

theorem expansion (right : Bool) (a : ℚ) (s k : ℕ) (D V : ComplexMat m) (A : Index right s k → ComplexMat m) :
    system right (datum D + mono (s*a) V) (series right a s k A) =
      (∑ i, ∑ j, mono (exponent a (2*k) (i.val+j.val))
        (piece right (A i) (input right s k D V i - A i) (A j))) - std m F := by
  rw [← series_input right a s k]
  let X := series right a s k A
  change form right X X - std m F +
    ((series right a s k (input right s k D V) - X)ᵀ * X * std m F +
      ((series right a s k (input right s k D V) - X)ᵀ * X * std m F)ᵀ) = _
  unfold X
  rw [← series_sub,series,series,ordinary_expand]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mono_piece,show exponent a k i.val + exponent a k j.val =
    exponent a (2*k) (i.val+j.val) by unfold exponent; push_cast; ring]
  rfl

theorem extract (right : Bool) (a : ℚ) (s k : ℕ) (D V : ComplexMat m)
    (A : Index right s k → ComplexMat m) (r : ℚ) :
    part r (system right (datum D + mono (s*a) V) (series right a s k A)) =
      (∑ i, ∑ j, if r=exponent a (2*k) (i.val+j.val) then
        piece right (A i) (input right s k D V i - A i) (A j) else 0)
        - if r=0 then std m ℂ else 0 := by
  rw [expansion,part_sub,std_const,show datum (std m ℂ) = mono 0 (std m ℂ) from rfl]
  simp only [part_sum,mono_part]


theorem exponent_eq (ha : 0 < a) (k i j : ℕ) :
    exponent a k i = exponent a k j ↔ i=j := by
  constructor
  · intro e
    have t : (i:ℚ)-k=(j:ℚ)-k := mul_right_cancel₀ ha.ne' e
    have u : (i:ℚ) = j := by linarith
    exact_mod_cast u
  · rintro rfl; rfl

theorem exponent_zero (ha : 0 < a) (k i : ℕ) :
    exponent a k i=0 ↔ i=k := by
  simpa [exponent] using exponent_eq ha k i k

theorem threshold_iff (ha : 0 < a) (right : Bool) (s k n : ℕ) :
    exponent a (2*k) n < threshold right s k a ↔
      n < s+(if right then 3*k else 5*k)+1 := by
  unfold exponent threshold
  rw [mul_lt_mul_iff_left₀ ha]
  cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> push_cast
  · rw [← Nat.cast_lt (α:=ℚ)]; push_cast; constructor <;> intro h <;> linarith
  · rw [← Nat.cast_lt (α:=ℚ)]; push_cast; constructor <;> intro h <;> linarith

theorem coefficient (ha : 0 < a) (D V : ComplexMat m)
    (A : Index right s k → ComplexMat m) (n : Index right s k) :
    part (exponent a (2*k) n.val) (system right (datum D + mono (s*a) V) (series right a s k A)) =
      row right s k D V A n := by
  rw [extract,row]
  simp only [exponent_zero ha,exponent_eq ha]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val ≤ n.val
  · rw [dite_eq_left h,Finset.sum_eq_single (⟨n.val-i.val,by omega⟩ : Index right s k)]
    · rw [ite_eq_left (by dsimp; omega)]
    · intro j _ u
      exact ite_eq_right (by intro e; apply u; apply Fin.ext; dsimp; omega)
    · simp
  rw [dite_eq_right h]
  exact Finset.sum_eq_zero (fun j _ => ite_eq_right (by omega))

theorem outside (ha : 0 < a) (D V : ComplexMat m) (A : Index right s k → ComplexMat m)
    (t : r < threshold right s k a)
    (v : ¬∃ n : Index right s k, r=exponent a (2*k) n.val) :
    part r (system right (datum D + mono (s*a) V) (series right a s k A)) = 0 := by
  have ne (n : ℕ) : r ≠ exponent a (2*k) n := by
    intro h
    have e := (threshold_iff ha right s k n).mp (h ▸ t)
    exact v ⟨⟨n,e⟩,h⟩
  have nr : r ≠ 0 := by simpa [exponent] using ne (2*k)
  rw [extract,ite_eq_right nr,sub_zero]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right (ne _)

theorem check_iff (ha : 0 < a) :
    check right s k D V A ↔
      low (threshold right s k a) (system right (datum D + mono (s*a) V) (series right a s k A)) := by
  rw [low_iff]
  constructor
  · intro h t ht
    by_cases e : ∃ n : Index right s k, t=exponent a (2*k) n.val
    · obtain ⟨n,rfl⟩ := e
      rw [coefficient ha,h n]
    exact outside ha D V A ht e
  intro h n
  rw [← coefficient ha]
  exact h _ ((threshold_iff ha right s k n.val).mpr n.isLt)

end SP03.Series.Jet.FiniteCore

namespace SP03.Series.Jet.FiniteJet
open Matrix
variable {m : ℕ} {s k : ℕ} {a : ℚ} {D V : ComplexMat m}

abbrev Index (s k : ℕ) := Fin (s+5*k+1)
abbrev series (a : ℚ) (s k : ℕ) (A : Index s k → ComplexMat m) :=
  FiniteCore.series false a s k A
abbrev row (s k : ℕ) (D V : ComplexMat m) (A : Index s k → ComplexMat m) :=
  FiniteCore.row false s k D V A
abbrev check (s k : ℕ) (D V : ComplexMat m) (A : Index s k → ComplexMat m) :=
  FiniteCore.check false s k D V A

variable {A : Index s k → ComplexMat m}
theorem check_iff (ha : 0 < a) :
    check s k D V A ↔ low (((s:ℚ) + 3*k + 1)*a)
      (PrimeLift.eqs (datum D + mono (s*a) V) (series a s k A)) :=
  FiniteCore.check_iff (right:=false) (s:=s) (k:=k) ha

theorem verified (ha : 0 < a) (h : check s k D V A) :
    low (-(k:ℚ)*a) (series a s k A) ∧
    part (-(k:ℚ)*a) (series a s k A) = A 0 ∧
    low (((s:ℚ) + 3*k + 1)*a) (PrimeLift.eqs (datum D + mono (s*a) V) (series a s k A)) :=
  ⟨FiniteCore.series_low (right:=false) (s:=s) (k:=k) ha A,
    FiniteCore.series_head (right:=false) (s:=s) (k:=k) ha A,(check_iff ha).mp h⟩

#print axioms verified
#print axioms check_iff
end SP03.Series.Jet.FiniteJet
end

