module
public import RA18.HeightWeight
public import RA18.HeightDesign
@[expose] public section
/-! A closed bound in the rank, without computing the elimination table.
The model uses squared mass coordinates and a unit probe per row choice. -/
open Matrix Finset MvPolynomial
noncomputable section
namespace RA18.Penalty

variable {ι : Type}

lemma coeffSum_monomial (m : ι →₀ ℕ) (c : ℤ) :
    coeffSum (monomial m c) = c.natAbs := by
  classical
  by_cases h : c = 0 <;> simp [coeffSum,support_monomial,h]

lemma coeffSum_add (p q : Expr ι) :
    coeffSum (p+q) ≤ coeffSum p + coeffSum q := by
  classical
  let s := p.support ∪ q.support
  have eq (f : Expr ι) (h : f.support ⊆ s) :
      coeffSum f = ∑ i ∈ s, (f.coeff i).natAbs := by
    refine sum_subset h fun i _ hi => ?_
    rw [notMem_support_iff.mp hi]
    rfl
  rw [eq _ support_add,eq _ subset_union_left,eq _ subset_union_right,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    simpa using (Int.natAbs_add_le (p.coeff i) (q.coeff i))

lemma coeffSum_neg (p : Expr ι) : coeffSum (-p) = coeffSum p := by simp [coeffSum]

lemma coeffSum_sum {κ : Type} (s : Finset κ) (f : κ → Expr ι) :
    coeffSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSum]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (coeffSum_add _ _).trans (Nat.add_le_add_left ih _)

lemma coeffSum_mul (p q : Expr ι) :
    coeffSum (p*q) ≤ coeffSum p * coeffSum q := by
  calc
    _ = coeffSum ((∑ i ∈ p.support, monomial i (p.coeff i)) *
        (∑ j ∈ q.support, monomial j (q.coeff j))) := by
      rw [← p.as_sum,← q.as_sum]
    _ ≤ _ := by
      change _ ≤ (∑ i ∈ p.support, (p.coeff i).natAbs) * ∑ j ∈ q.support, (q.coeff j).natAbs
      rw [Finset.sum_mul,Finset.sum_mul]
      refine (coeffSum_sum _ _).trans (sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum,Finset.mul_sum]
      refine (coeffSum_sum _ _).trans (sum_le_sum fun j _ => ?_)
      rw [monomial_mul_monomial,coeffSum_monomial,Int.natAbs_mul]

structure Measure (p : Expr ι) (d h : ℕ) : Prop where
  degree : p.totalDegree ≤ d
  size : coeffSum p ≤ h

namespace Measure
variable {p q : Expr ι} {d e h k : ℕ}

lemma mono (hp : Measure p d h) (hd : d ≤ e) (hh : h ≤ k) : Measure p e k :=
  ⟨hp.degree.trans hd,hp.size.trans hh⟩

lemma one : Measure (1 : Expr ι) 0 1 := by
  exact ⟨totalDegree_one.le,(coeffSum_monomial 0 1).le⟩

lemma zero : Measure (0 : Expr ι) 0 1 := by
  constructor <;> simp [totalDegree_zero,coeffSum]

lemma var (i : ι) : Measure (X i) 1 1 :=
  ⟨(totalDegree_X _).le,(coeffSum_monomial (Finsupp.single i 1) 1).le⟩

lemma add (hp : Measure p d h) (hq : Measure q e k) :
    Measure (p+q) (max d e) (h+k) :=
  ⟨(totalDegree_add _ _).trans (max_le_max hp.degree hq.degree),
   (coeffSum_add _ _).trans (Nat.add_le_add hp.size hq.size)⟩

lemma sub (hp : Measure p d h) (hq : Measure q e k) :
    Measure (p-q) (max d e) (h+k) := by
  rw [sub_eq_add_neg]
  exact hp.add (show Measure (-q) e k by
    exact ⟨(totalDegree_neg _).trans_le hq.degree,(coeffSum_neg _).trans_le hq.size⟩)

lemma mul (hp : Measure p d h) (hq : Measure q e k) :
    Measure (p*q) (d+e) (h*k) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.degree hq.degree),
   (coeffSum_mul _ _).trans (Nat.mul_le_mul hp.size hq.size)⟩

lemma square (hp : Measure p d h) : Measure (p^2) (d+d) (h^2) := by
  simp only [sq]
  exact hp.mul hp

lemma sum {κ : Type} (s : Finset κ) (f : κ → Expr ι) (hf : ∀ i, Measure (f i) d h) :
    Measure (∑ i ∈ s, f i) d (s.card * h) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (hf i).degree),?_⟩
  calc
    _ ≤ ∑ i ∈ s, coeffSum (f i) := coeffSum_sum _ _
    _ ≤ ∑ _i ∈ s, h := sum_le_sum fun i _ => (hf i).size
    _ = _ := by simp


variable [Fintype ι]

lemma deg_le (hp : Measure p d h) : deg p ≤ d := by
  unfold deg
  rw [show (fun m : ι →₀ ℕ => ∑ j, m j) =
      (fun m => m.sum fun _ e => e) by
    funext m
    exact (Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)).symm]
  exact hp.degree

lemma derivative (hp : Measure p d h) (i : ι) :
    deg (pderiv i p) ≤ d-1 ∧ coeffSum (pderiv i p) ≤ d*h := by
  classical
  let u := Finsupp.single i (1:ℕ)
  have hs (m) (hm : m ∈ (pderiv i p).support) : m + u ∈ p.support := by
    rw [mem_support_iff]
    intro he
    apply mem_support_iff.mp hm
    rw [coeff_pderiv,he,zero_mul]
  have hb (m) (hm : m ∈ (pderiv i p).support) : (∑ j, m j) + 1 ≤ d := by
    have hl := (deg_ge p (hs m hm)).trans hp.deg_le
    simpa [u,Finsupp.add_apply,sum_add_distrib,Finsupp.single_apply] using hl
  constructor
  · refine Finset.sup_le fun m hm => ?_
    exact Nat.le_sub_of_add_le (hb m hm)
  apply le_trans _ (Nat.mul_le_mul_left d hp.size)
  rw [coeffSum,coeffSum,Finset.mul_sum]
  refine sum_le_sum_of_injOn (fun m => m + u) ?_ ?_ ?_ (fun _ _ _ => Nat.zero_le _)
  · exact (show Function.Injective (fun m : ι →₀ ℕ => m + u) from
      fun _ _ h => add_right_cancel h).injOn
  · exact image_subset_iff.mpr hs
  intro m hm
  have hm' := Nat.add_le_add_right
    (single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (mem_univ i)) 1
  have hmi := hm'.trans (hb m hm)
  rw [coeff_pderiv,Int.natAbs_mul,mul_comm d]
  exact Nat.mul_le_mul_left _ (by exact_mod_cast hmi)

end Measure
end RA18.Penalty

namespace RA18.Height
open Penalty Contact Design

variable {m r : ℕ}

def varCount (r : ℕ) : ℕ :=
  1 + (Higher.count r + (Higher.count r).choose r) * (r + 1)

def eqCount (r : ℕ) : ℕ := 1 + r^2 + 2 * (Higher.count r).choose r

def eqHeight (r : ℕ) : ℕ := 2 + Higher.count r + r + 2 * Higher.count r * r^2

def stepGrowth (r : ℕ) : ℕ := 3 + 12 * (eqCount r * eqHeight r ^ 2)

/-- Bound on the sum of absolute coefficients for the explicit integer
polynomial produced from the design with squared slack variables. -/
def explicitHeight (r : ℕ) : ℕ :=
  (1 + stepGrowth r ^ (12 * varCount r + 2)) ^ (12 ^ varCount r)

lemma card_choices (m r : ℕ) : Fintype.card (Choice (Fin m) r) = m.choose r := by
  simpa only [Fintype.card_fin] using Fintype.card_finset_len (α := Fin m) r

lemma variables_le (hm : m ≤ Higher.count r) : Fintype.card (DesignVars m r) ≤ varCount r := by
  calc
    _ = 1 + (m + m.choose r) * (r + 1) := by
      simp only [DesignVars,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,
        Fintype.card_fin,card_choices]
      ring
    _ ≤ _ := Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.add_le_add hm (Nat.choose_le_choose r hm))) 1

lemma equations_le (hm : m ≤ Higher.count r) : Fintype.card (Equations m r) ≤ eqCount r := by
  calc
    _ = 1 + r^2 + 2 * m.choose r := by
      simp only [Equations,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,
        Fintype.card_fin,card_choices]
      ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.choose_le_choose r hm)) _

lemma objective_bound (m r : ℕ) : Measure (objective m r) 2 1 :=
  (Measure.var (ι := DesignVars m r) (.inl ())).square

set_option maxHeartbeats 1000000 in
lemma equation_bound (hm : m ≤ Higher.count r) (c : Equations m r) :
    Measure (equation X c) 6 (eqHeight r) := by
  let V : DesignVars m r → Expr (DesignVars m r) := X
  have hw (i : Fin m) : Measure (w V i) 2 1 := (Measure.var (ι := DesignVars m r) _).square
  have ha (i : Fin m) (j : Fin r) : Measure (a V i j) 1 1 := Measure.var (ι := DesignVars m r) _
  have hx (S : Choice (Fin m) r) (j : Fin r) : Measure (x V S j) 1 1 := Measure.var (ι := DesignVars m r) _
  have hax (S : Choice (Fin m) r) (i : Fin m) :
      Measure ((a V *ᵥ x V S) i) 2 r := by
    have h := Measure.sum univ _ fun j => (ha i j).mul (hx S j)
    rw [card_univ,Fintype.card_fin,one_mul,mul_one] at h
    exact h
  rcases c with ⟨⟩|⟨j,k⟩|S|S
  · have h := Measure.sum univ _ hw
    rw [card_univ,Fintype.card_fin,mul_one] at h
    have hu : Measure ((unused V)^2) 2 1 := (Measure.var (ι := DesignVars m r) _).square
    exact ((h.add hu).sub Measure.one).mono (by decide) (by unfold eqHeight; omega)
  · have h := Measure.sum univ _ fun i => (ha i j).mul (ha i k)
    rw [card_univ,Fintype.card_fin,one_mul,mul_one] at h
    have hid : Measure ((1 : Matrix (Fin r) (Fin r) (Expr (DesignVars m r))) j k) 0 1 := by
      rw [Matrix.one_apply]
      split
      · exact Measure.one
      exact Measure.zero
    exact (h.sub hid).mono (by decide) (by unfold eqHeight; omega)
  · have h := Measure.sum univ _ fun j => (hx S j).mul (hx S j)
    rw [card_univ,Fintype.card_fin,one_mul,mul_one] at h
    exact (h.sub Measure.one).mono (by decide) (by unfold eqHeight; omega)
  · have hs := Measure.sum S.val _ fun i => (hax S i).square
    have he : Measure ((Design.residual V S)^2) 2 1 := (Measure.var (ι := DesignVars m r) _).square
    have h := Measure.sum univ _ fun i => (hw i).mul (hax S i).square
    rw [card_univ,Fintype.card_fin,one_mul] at h
    refine ((hs.add he).sub h).mono (by decide) ?_
    have hc := Finset.card_le_univ S.val
    rw [Fintype.card_fin] at hc
    unfold eqHeight
    rw [mul_assoc 2]
    have h₁ := Nat.mul_le_mul_right (r^2) (hc.trans hm)
    have h₂ := Nat.mul_le_mul_right (r^2) hm
    omega

lemma penalty_bound (hm : m ≤ Higher.count r) :
    Measure (penalty m r) 12 (eqCount r * eqHeight r ^ 2) := by
  have h := Measure.sum univ _ fun c => (equation_bound hm c).square
  rw [card_univ] at h
  exact h.mono (by decide) (Nat.mul_le_mul_right _ (equations_le hm))


lemma exponent_le (hm : m ≤ Higher.count r) :
    exponent (objective m r) (penalty m r) ≤ 12 := by
  unfold exponent
  refine Nat.succ_le_succ (Finset.sup_le fun i _ => max_le ?_ ?_)
  · exact ((objective_bound m r).derivative i).1.trans (by decide)
  · exact ((penalty_bound hm).derivative i).1

lemma factor_le (hm : m ≤ Higher.count r) :
    factor (objective m r) (penalty m r) ≤ stepGrowth r := by
  unfold factor stepGrowth
  rw [show 3 + 12 * (eqCount r * eqHeight r^2) = 1 + (2*1 + 12*(eqCount r*eqHeight r^2))
    by omega]
  refine Nat.add_le_add_left (Finset.sup_le fun i _ => ?_) _
  exact Nat.add_le_add ((objective_bound m r).derivative i).2
    ((penalty_bound hm).derivative i).2

lemma four_le_explicit (r : ℕ) : 4 ≤ explicitHeight r := by
  have hk : 3 ≤ stepGrowth r := Nat.le_add_right _ _
  have hf : 0 < 12 * varCount r + 2 := by omega
  have ht := hk.trans (Nat.le_self_pow hf.ne' _)
  exact le_trans (show 4 ≤ 1 + stepGrowth r ^ (12 * varCount r + 2) by omega)
    (Nat.le_self_pow (pow_ne_zero _ (by decide : 12 ≠ (0:ℕ))) _)

theorem explicit_bound (hm : m ≤ Higher.count r) :
    weightBound (objective m r) (penalty m r) (exponent (objective m r) (penalty m r))
      ≤ explicitHeight r := by
  let g := objective m r
  let p := penalty m r
  let d := exponent g p
  have hd : d ≤ 12 := exponent_le hm
  have hl := variables_le hm
  have hf : fuel g d ≤ 12 * varCount r + 2 := by
    rw [fuel,mul_comm]
    exact Nat.add_le_add (Nat.mul_le_mul hd hl) (objective_bound m r).deg_le
  have hK : factor g p ^ fuel g d ≤ stepGrowth r ^ (12 * varCount r + 2) :=
    (Nat.pow_le_pow_left (factor_le hm) _).trans
      (Nat.pow_le_pow_right (by unfold stepGrowth; omega) hf)
  have hb : 1 + coeffSum g * factor g p ^ fuel g d ≤
      1 + stepGrowth r ^ (12 * varCount r + 2) := by
    refine Nat.add_le_add_left ?_ 1
    exact (Nat.mul_le_mul (objective_bound m r).size hK).trans_eq (one_mul _)
  have hM : d ^ Fintype.card (DesignVars m r) ≤ 12 ^ varCount r :=
    (Nat.pow_le_pow_left hd _).trans (Nat.pow_le_pow_right (by decide) hl)
  exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by omega) hM)

#print axioms explicit_bound
#print axioms four_le_explicit
end RA18.Height
