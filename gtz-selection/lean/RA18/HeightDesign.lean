module
public import RA18.Attainment
public import RA18.PenaltyDefs
@[expose] public section

/-! A bounded polynomial model for the optimal mass. We use the attained
support size and unit column-space probes. Squaring the weight coordinates
and introducing one real residual per inequality yields a single polynomial
with integer coefficients which is nonnegative everywhere. -/

open Matrix MvPolynomial
open Finset hiding val
noncomputable section
namespace RA18.Height
open Contact Penalty

variable {m r : ℕ}

/-- Coordinates for the unused mass, row weights, design matrix, unit probes
and the individual residuals in the selection inequalities. -/
abbrev DesignVars (m r : ℕ) :=
  Unit ⊕ Fin m ⊕ (Fin m × Fin r) ⊕ (Choice (Fin m) r × Fin r) ⊕ Choice (Fin m) r

namespace Design

abbrev Equations (m r : ℕ) :=
  Unit ⊕ (Fin r × Fin r) ⊕ Choice (Fin m) r ⊕ Choice (Fin m) r

variable {R : Type} [CommRing R]

def unused (z : DesignVars m r → R) := z (.inl ())

def w (z : DesignVars m r → R) (i : Fin m) := (z (.inr (.inl i)))^2

def a (z : DesignVars m r → R) : Matrix (Fin m) (Fin r) R :=
  Matrix.of fun i j => z (.inr (.inr (.inl (i,j))))

def x (z : DesignVars m r → R) (S : Choice (Fin m) r) (j : Fin r) :=
  z (.inr (.inr (.inr (.inl (S,j)))))

def residual (z : DesignVars m r → R) (S : Choice (Fin m) r) :=
  z (.inr (.inr (.inr (.inr S))))

def equation (z : DesignVars m r → R) : Equations m r → R
  | .inl _ => (∑ i, w z i) + (unused z)^2 - 1
  | .inr (.inl (j,k)) => ((a z)ᵀ * a z) j k - (1 : Matrix (Fin r) (Fin r) R) j k
  | .inr (.inr (.inl S)) => (x z S ⬝ᵥ x z S) - 1
  | .inr (.inr (.inr S)) =>
      (∑ i ∈ S.val, ((a z *ᵥ x z S) i)^2) + (residual z S)^2 -
        ∑ i, w z i * ((a z *ᵥ x z S) i)^2

lemma eval_equation (z : DesignVars m r → ℝ) (c : Equations m r) :
    val (equation (X (R := ℤ)) c) z = equation z c := by
  rcases c with _|⟨j,k⟩|S|S
  all_goals
    simp [val,equation,w,unused,a,x,residual,Matrix.mul_apply,Matrix.one_apply,
      mulVec,dotProduct,Function.swap, apply_ite (eval₂ (Int.castRingHom ℝ) z)]

end Design

open Design

def objective (m r : ℕ) : MvPolynomial (DesignVars m r) ℤ := (unused X)^2

def penalty (m r : ℕ) : MvPolynomial (DesignVars m r) ℤ :=
  ∑ c : Equations m r, (equation X c)^2

lemma eval_objective (z : DesignVars m r → ℝ) :
    val (objective m r) z = (unused z)^2 := by
  simp [val,objective,unused]

lemma eval_penalty (z : DesignVars m r → ℝ) :
    val (penalty m r) z = ∑ c : Equations m r, (equation z c)^2 := by
  unfold val penalty
  rw [eval₂_sum]
  exact sum_congr rfl fun c _ => by
    rw [eval₂_pow]
    exact congrArg (fun t : ℝ => t^2) (eval_equation z c)

lemma penalty_nonneg (z : DesignVars m r → ℝ) : 0 ≤ val (penalty m r) z := by
  rw [eval_penalty]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

lemma penalty_zero (z : DesignVars m r → ℝ) :
    val (penalty m r) z = 0 ↔
      mass (w z) + (unused z)^2 = 1 ∧ ortho (a z) ∧
      (∀ S, x z S ⬝ᵥ x z S = 1) ∧
      ∀ S : Choice (Fin m) r, sample (a z) S.val (x z S) + (residual z S)^2 = Contact.cost (a z) (w z) (x z S) := by
  have he : val (penalty m r) z = 0 ↔ ∀ c, equation z c = 0 := by
    rw [eval_penalty,sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg _)]
    simp
  rw [he]
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (h (.inl ())),
      Matrix.ext fun j k => sub_eq_zero.mp (h (.inr (.inl (j,k)))),
      fun S => sub_eq_zero.mp (h (.inr (.inr (.inl S)))),
      fun S => sub_eq_zero.mp (h (.inr (.inr (.inr S))))⟩
  rintro ⟨hm,ho,hx,hs⟩ (u|⟨j,k⟩|S|S)
  · exact sub_eq_zero.mpr hm
  · exact sub_eq_zero.mpr (congrFun (congrFun ho j) k)
  · exact sub_eq_zero.mpr (hx S)
  · exact sub_eq_zero.mpr (hs S)

theorem penalty_sound {z : DesignVars m r → ℝ} (hz : val (penalty m r) z = 0) :
    ortho (a z) ∧ Feasible (a z) (w z) ∧ val (objective m r) z = 1 - mass (w z) := by
  obtain ⟨hm,ho,hx,hs⟩ := (penalty_zero z).mp hz
  refine ⟨ho,⟨fun _ => sq_nonneg _,?_,fun S => ?_⟩,?_⟩
  · linarith [sq_nonneg (unused z)]
  · have hne : x z S ≠ 0 := by
      intro h
      have hu := hx S
      simp [h] at hu
    exact ⟨_,hne,(le_add_of_nonneg_right (sq_nonneg _)).trans_eq (hs S)⟩
  rw [eval_objective]
  linarith

private lemma unit_entry {ι : Type} [Fintype ι] (u : ι → ℝ) (hu : u ⬝ᵥ u = 1)
    (i : ι) : (u i)^2 ≤ 1 := by
  rw [sq]
  exact (single_le_sum (f := fun i => u i * u i)
    (fun i _ => mul_self_nonneg _) (mem_univ i)).trans_eq hu

theorem penalty_cube {z : DesignVars m r → ℝ} (hz : val (penalty m r) z = 0) :
    ∀ i, |z i| ≤ 1 := by
  obtain ⟨hm,ho,hx,hs⟩ := (penalty_zero z).mp hz
  have hmass : mass (w z) ≤ 1 := by linarith [sq_nonneg (unused z)]
  have hw (i : Fin m) : w z i ≤ 1 :=
    (single_le_sum (f := w z) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hmass
  have hentry (c : ℝ) (h : c^2 ≤ 1) : |c| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  intro v
  apply hentry
  rcases v with ⟨⟩|i|⟨i,j⟩|⟨S,j⟩|S
  · change (unused z)^2 ≤ 1
    have hnon : 0 ≤ mass (w z) := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · exact hw i
  · have h := congrFun (congrFun ho j) j
    rw [Matrix.one_apply_eq] at h
    exact unit_entry (fun i => a z i j) h i
  · exact unit_entry (x z S) (hx S) j
  change (residual z S)^2 ≤ 1
  have h1 : 0 ≤ sample (a z) S.val (x z S) := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : Contact.cost (a z) (w z) (x z S) ≤ 1 := by
    refine le_trans (b := mass (w z)) ?_ hmass
    apply sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (sq_nonneg _)
    exact unit_entry _ ((norm_eq ho _).trans (hx S)) _
  linarith [hs S]

namespace Design

/-- Normalize each witness in the attained design without changing its
quadratic comparison. -/
lemma unit_probes {A : Frame (Fin m) r} {u : Fin m → ℝ} (hf : Feasible A u) :
    ∃ Y : Choice (Fin m) r → Fin r → ℝ, ∀ S,
      Y S ⬝ᵥ Y S = 1 ∧ sample A S.val (Y S) ≤ Contact.cost A u (Y S) := by
  suffices hh : ∀ S : Choice (Fin m) r, ∃ y : Fin r → ℝ,
      y ⬝ᵥ y = 1 ∧ sample A S.val y ≤ Contact.cost A u y by
    choose f h using hh
    exact ⟨f,h⟩
  intro S
  obtain ⟨v,hv,he⟩ := hf.2.2 S
  let c := (Real.sqrt (v ⬝ᵥ v))⁻¹
  refine ⟨c • v,?_,?_⟩
  · have hp := self_pos hv
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,← sq,c,
      inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  unfold sample Contact.cost
  simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  simp only [mul_left_comm (u _) (c^2),← mul_sum]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

def encode (A : Frame (Fin m) r) (u : Fin m → ℝ)
    (Y : Choice (Fin m) r → Fin r → ℝ) : DesignVars m r → ℝ
  | .inl _ => Real.sqrt (1 - mass u)
  | .inr (.inl i) => Real.sqrt (u i)
  | .inr (.inr (.inl (i,j))) => A i j
  | .inr (.inr (.inr (.inl (S,j)))) => Y S j
  | .inr (.inr (.inr (.inr S))) =>
      Real.sqrt (Contact.cost A u (Y S) - sample A S.val (Y S))

end Design

theorem penalty_complete {A : Frame (Fin m) r} (ho : ortho A) {u : Fin m → ℝ}
    (hf : Feasible A u) :
    ∃ z, val (penalty m r) z = 0 ∧ val (objective m r) z = 1 - mass u := by
  obtain ⟨Y,hY⟩ := unit_probes hf
  let z := encode A u Y
  have hw : w z = u := funext fun i => Real.sq_sqrt (hf.1 i)
  have ha : a z = A := rfl
  have hy : x z = Y := rfl
  have hv : (unused z)^2 = 1 - mass u := Real.sq_sqrt (sub_nonneg.mpr hf.2.1)
  refine ⟨z,(penalty_zero z).mpr ?_,(eval_objective z).trans hv⟩
  rw [hw,ha,hy,hv]
  refine ⟨by ring,ho,fun S => (hY S).1,fun S => ?_⟩
  change sample A S.val (Y S) +
    (Real.sqrt (Contact.cost A u (Y S) - sample A S.val (Y S)))^2 = _
  rw [Real.sq_sqrt (sub_nonneg.mpr (hY S).2)]
  ring

/-- At a suitable support size the fixed-rank gap is the largest objective
value on the real zero set of a nonnegative integer polynomial. -/
theorem exists_design (hr : 0 < r) :
    ∃ m ≤ Higher.count r, Penalty.Attains (objective m r) (penalty m r)
      (1 - (ceilingSq r)⁻¹) := by
  obtain ⟨m,hm,⟨A,u⟩,⟨ho,hf⟩,he⟩ := Set.mem_iUnion₂.mp (attainment hr).1
  have hd : m ≤ Higher.count r := Nat.le_of_lt_succ (mem_range.mp hm)
  change mass u = (ceilingSq r)⁻¹ at he
  refine ⟨m,hd,2,by norm_num,penalty_nonneg,fun z hz => ?_,?_⟩
  · refine ⟨fun i => (penalty_cube hz i).trans_lt (by norm_num),?_⟩
    obtain ⟨ho',hf',hv⟩ := penalty_sound hz
    have hl : mass (w z) ∈ levels r :=
      Set.mem_iUnion₂.mpr ⟨m,hm,(a z,w z),⟨ho',hf'⟩,rfl⟩
    rw [hv]
    exact sub_le_sub_left (level_lower hr hl) 1
  rw [← he]
  exact penalty_complete ho hf

#print axioms penalty_cube
#print axioms exists_design
end RA18.Height
