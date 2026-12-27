module
public import RA18.RecTwoTree
@[expose] public section

/-!
An unconditional half-of-the-rows choice on the ternary tower. Take both
components of every retained complex row, irrespective of its terminal phase.
-/
open Complex
open scoped ComplexConjugate
noncomputable section
namespace RA18.RecTwo
set_option maxHeartbeats 900000

lemma Cube.unit {ω : ℂ} (hw : Cube ω) : normSq ω = 1 := by
  apply Complex.ofReal_injective
  rw [← mul_conj,hw.adj,← pow_succ',hw.cubic,ofReal_one]

lemma obs_square (p q w : ℂ) : normSq (obs p q w) = normSq (p+w*q)/3 := by
  rw [obs,normSq_div,normSq_ofReal,← pow_two,Real.sq_sqrt (by norm_num)]

lemma obs_total {ω : ℂ} (hw : Cube ω) (p q : ℂ) :
    normSq (obs p q 1) + normSq (obs p q ω) + normSq (obs p q (ω^2)) =
      normSq p + normSq q := by
  rw [obs_square,obs_square,obs_square,one_mul]
  rw [normSq_add,normSq_add,normSq_add,normSq_mul,normSq_mul,map_pow,hw.unit]
  have h : p*conj q + p*conj (ω*q) + p*conj (ω^2*q) = 0 := by
    rw [← mul_add,← mul_add,← map_add,← map_add,
      show q+ω*q+ω^2*q=(1+ω+ω^2)*q by ring,hw.rel]
    simp
  have h' := congrArg Complex.re h
  rw [add_re,add_re,zero_re] at h'
  linarith

def alpha (δ : ℝ) := (2-3*δ)/(4*(1-3*δ))

lemma one_pair {δ : ℝ} (hd : δ ≤ 1/8) (p q : ℂ) :
    alpha δ * (0-4*δ*normSq p) ≤ normSq (p+q)/3 - δ*(normSq p + normSq q) := by
  have hh : 0 < 1-3*δ := by linarith
  have h := normSq_nonneg (p+((1-3*δ:ℝ):ℂ)*q)
  rw [normSq_add,normSq_mul,normSq_ofReal,map_mul,conj_ofReal,
    mul_left_comm p,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at h
  rw [normSq_add,alpha]
  field_simp
  linarith only [h]

lemma two_pairs {δ : ℝ} (hd : δ ≤ 1/8) (p q : ℂ) :
    alpha δ * (normSq p-4*δ*normSq p) ≤
      normSq p + normSq q - normSq (p+q)/3 - δ*(normSq p + normSq q) := by
  have hh : 0 < 1-3*δ := by linarith
  have hk : 0 < 2-3*δ := by linarith
  have h := normSq_nonneg (p+((-(2-3*δ):ℝ):ℂ)*q)
  rw [normSq_add,normSq_mul,normSq_ofReal,map_mul,conj_ofReal,
    mul_left_comm p,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at h
  have h' : (1-δ)*(1-3*δ)/(2-3*δ) * normSq p ≤
      normSq p + normSq q - normSq (p+q)/3 - δ*(normSq p + normSq q) := by
    rw [normSq_add,div_mul_eq_mul_div,div_le_iff₀ hk]
    linarith only [h]
  apply le_trans _ h'
  rw [show normSq p-4*δ*normSq p=(1-4*δ)*normSq p by ring,alpha,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
  field_simp
  nlinarith only [sq_nonneg δ]

def retained (b : Bool) (p : ℂ) := if b then normSq p else 0
def keep (b : Bool) := ![true,b,false]

lemma pairs_local {ω : ℂ} (hw : Cube ω) {δ : ℝ} (hd : δ ≤ 1/8)
    (b : Bool) (p q : ℂ) :
    alpha δ * (retained b p - 4*δ*normSq p) ≤
      (∑ j, retained (keep b j) (obs p q (rot ω j))) -
      δ*(∑ j, normSq (obs p q (rot ω j))) := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change _ ≤ (normSq (obs p q 1) + retained b (obs p q ω) + 0) -
    δ * (normSq (obs p q 1) + normSq (obs p q ω) + normSq (obs p q (ω^2)))
  rw [obs_total hw,add_zero]
  cases b
  · rw [obs_square,one_mul]
    simp only [retained,Bool.false_eq_true,ite_false,add_zero]
    exact one_pair hd p q
  · simp only [retained,ite_true]
    rw [eq_sub_of_add_eq (obs_total hw p q),obs_square]
    have h := two_pairs hd p (ω^2*q)
    rw [normSq_mul,map_pow,hw.unit,one_pow,one_mul] at h
    exact h


def mass (b : Bool) : ℕ := if b then 1 else 0

def Paired (S : Stage) (δ : ℝ) : Prop :=
  ∃ b : S.I → Bool, 2*(∑ i, mass (b i)) = Fintype.card S.I ∧
    ∀ p : S.P, δ * ∑ i, normSq (S.eval p i) ≤ ∑ i, retained (b i) (S.eval p i)

lemma paired_base : Paired base (1/2) := by
  change ∃ b : Bool → Bool, 2*(∑ i, mass (b i)) = Fintype.card Bool ∧
    ∀ p : ℂ, 1/2 * ∑ _i : Bool, normSq p ≤ ∑ i, retained (b i) p
  refine ⟨id,by decide,fun p => ?_⟩
  simp [retained]

lemma paired_step {ω : ℂ} (hw : Cube ω) {S : Stage} {δ : ℝ}
    (hd : δ ≤ 1/8) (hs : Paired S (4*δ)) : Paired (layer ω S) δ := by
  obtain ⟨b,hm,hu⟩ := hs
  change ∃ f : S.I × Fin 3 → Bool, 2*(∑ i, mass (f i)) = Fintype.card (S.I × Fin 3) ∧
    ∀ p : S.P × (S.I → ℂ), δ * ∑ ij : S.I × Fin 3, normSq (obs (S.eval p.1 ij.1) (p.2 ij.1) (rot ω ij.2)) ≤
      ∑ ij, retained (f ij) (obs (S.eval p.1 ij.1) (p.2 ij.1) (rot ω ij.2))
  refine ⟨fun ij => keep (b ij.1) ij.2,?_,fun p => ?_⟩
  · rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin]
    have inner (i : S.I) : ∑ j, mass (keep (b i) j) = 1+mass (b i) := by
      rw [Fin.sum_univ_three]
      exact add_zero _
    simp only [inner,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    omega
  · rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    have ap : 0 < alpha δ := by
      exact div_pos (by linarith) (by linarith)
    have hp := mul_nonneg ap.le (sub_nonneg.mpr (hu p.1))
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum] at hp
    apply sub_nonneg.mp
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact hp.trans (Finset.sum_le_sum fun i _ => pairs_local hw hd (b i) _ (p.2 i))

theorem paired_tower {ω : ℂ} (hw : Cube ω) (k : ℕ) :
    Paired (tower ω k) (1/(2*4^k)) := by
  induction k with
  | zero => simpa [tower] using paired_base
  | succ k ih =>
    have h₁ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=k)
    apply paired_step hw
    · rw [pow_succ]
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ)<8) (by linarith))
    · rw [pow_succ,show (4:ℝ)*(1/(2*(4^k*4)))=1/(2*4^k) by field_simp]
      exact ih

def PairedBound (S : Stage) (C : ℝ) : Prop :=
  ∃ b : S.I → Bool, 2*(∑ i, mass (b i)) = Fintype.card S.I ∧
    ∀ D : S.I → ℂ, UnitRow D → ∀ p : S.P,
      ∑ i, normSq (D i*S.eval p i) ≤ C * ∑ i, retained (b i) (D i*S.eval p i)

lemma Paired.bound {S : Stage} {K C : ℝ} (hs : Paired S (1/K))
    (hk : 0 < K) (hc : K ≤ C) : PairedBound S C := by
  obtain ⟨b,hm,hu⟩ := hs
  refine ⟨b,hm,fun D hD p => ?_⟩
  unfold UnitRow at hD
  simp only [retained,normSq_mul,hD,one_mul]
  have h := hu p
  rw [one_div,← div_eq_inv_mul,div_le_iff₀ hk,mul_comm] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ => by
    unfold retained
    split
    · exact normSq_nonneg _
    · exact le_rfl)

theorem paired_small {ω : ℂ} (hw : Cube ω) {k : ℕ} (hk : k ≤ 2) :
    PairedBound (tower ω k) (2*(Fintype.card (tower ω k).I : ℝ)) := by
  apply (paired_tower hw k).bound (by positivity)
  rw [size]
  push_cast
  interval_cases k <;> norm_num

#print axioms paired_tower
#print axioms paired_small
end RA18.RecTwo
