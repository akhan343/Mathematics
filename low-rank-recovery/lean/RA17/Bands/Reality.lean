module

public import Mathlib
public import RA17.Recovery
public import RA17.Bands.Defs

/-!
# Real measurements from conjugate bands

Both coordinates are changed by the same invertible complex matrix. Writing
J for reversal, U = (1+i) I + (1-i) J gives the change X ↦ U X Uᵀ / 2.
The formulas below verify the needed properties directly. Every band is
tested by real part plus imaginary part. On opposite bands this recovers
both parts, while the central samples are already real.
-/

noncomputable section
@[expose] public section
namespace RA17.Bands

variable {d p : ℕ}

/-- Real matrices in coordinates where reversal acts by conjugation. -/
def toBands (d : ℕ) : Mat (d+1) →ₗ[ℝ] CMat d where
  toFun X := Matrix.of fun i j =>
    ⟨X i j.rev + X i.rev j, X i j - X i.rev j.rev⟩
  map_add' X Y := by
    apply Matrix.ext
    intro i j
    apply Complex.ext <;> simp <;> ring
  map_smul' a X := by
    apply Matrix.ext
    intro i j
    apply Complex.ext <;> simp <;> ring

theorem toBands_reality (X : Mat (d+1)) (i j : Fin (d+1)) :
    toBands d X i.rev j.rev = star (toBands d X i j) := by
  apply Complex.ext <;> simp [toBands]
  ring

theorem toBands_injective (d : ℕ) : Function.Injective (toBands d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X h
  apply Matrix.ext
  intro i j
  have a := congrArg (fun M : CMat d => (M i j.rev).re) h
  have b := congrArg (fun M : CMat d => (M i j).im) h
  simp [toBands] at a b
  rw [Matrix.zero_apply]
  linarith

/-- Apply the coordinate change separately to a pair of real factors. -/
theorem toBands_rank {X : Mat (d+1)} (hX : X.rank ≤ 2) : (toBands d X).rank ≤ 2 := by
  obtain ⟨L,R,rfl⟩ := (rank_le_iff X).mp hX
  let U : Matrix (Fin (d+1)) (Fin 2) ℂ := Matrix.of fun i a =>
    ⟨L i a + L i.rev a, L i a - L i.rev a⟩
  let V : Matrix (Fin 2) (Fin (d+1)) ℂ := Matrix.of fun a j =>
    ⟨(R a j + R a j.rev)/2, (R a j - R a j.rev)/2⟩
  refine (Matrix.rank_le_iff_exists_eq_mul _ 2).mpr ⟨U,V,?_⟩
  apply Matrix.ext
  intro i j
  apply Complex.ext <;>
    simp [toBands,Matrix.mul_apply,Fin.sum_univ_two,U,V] <;> ring

private theorem rev_budget (hp : 0 < p) (hd : p < d) (z : Fin (2*d+1)) :
    budget d p z.rev.val = budget d p z.val := by
  simp only [budget,Fin.val_rev]
  split_ifs <;> omega

/-- The sample on the reverse band recovers the conjugate. -/
theorem reverse_sample (q : Slot d → ℂ) (hq : ∀ s, q (flip s) = star (q s))
    (A : CMat d) (ha : ∀ i j, A i.rev j.rev = star (A i j))
    (z : Fin (2*d+1)) (l : Fin 3) :
    sample q A z.rev l = star (sample q A z l) := by
  symm
  simp only [sample,star_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  have hs : i.rev.val + j.rev.val = z.rev.val ↔ i.val + j.val = z.val := by
    simp only [Fin.val_rev]
    omega
  have hc : q (z.rev,l,i.rev) = star (q (z,l,i)) := hq (z,l,i)
  change star (if i.val+j.val=z.val then q (z,l,i) * A i j else 0) =
    if i.rev.val+j.rev.val=z.rev.val then q (z.rev,l,i.rev) * A i.rev j.rev else 0
  simp only [hs,hc,ha]
  split <;> simp [star_mul,mul_comm]


/-- Each active pair of band and test indices supplies one real coordinate. -/
abbrev BandIndex (d p : ℕ) := Σ z : Fin (2*d+1), Fin (budget d p z.val)

private theorem sum_indicator {n : ℕ} (a : ℕ) (ha : a < n) :
    (∑ i : Fin n, if i.val = a then 1 else 0 : ℕ) = 1 := by
  have he (i : Fin n) : i.val = a ↔ i = ⟨a,ha⟩ := by rw [Fin.ext_iff]
  simp [he]

theorem band_count (hp : 0 < p) (hd : p < d) :
    Fintype.card (BandIndex d p) = 4*(d+1)-5 := by
  simp only [BandIndex,Fintype.card_sigma,Fintype.card_fin]
  have e (z : Fin (2*d+1)) :
      budget d p z.val + (if z.val = 0 then 1 else 0) + (if z.val = 2*d then 1 else 0) +
        (if z.val = d-p then 1 else 0) + (if z.val = d+p then 1 else 0) =
        2 + (if z.val = d then 1 else 0) := by
    unfold budget
    split_ifs <;> omega
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => e z)
  simp only [Finset.sum_add_distrib,sum_indicator 0 (by omega : 0 < 2*d+1),
    sum_indicator (2*d) (by omega : 2*d < 2*d+1),
    sum_indicator (d-p) (by omega : d-p < 2*d+1),
    sum_indicator (d+p) (by omega : d+p < 2*d+1),
    sum_indicator d (by omega : d < 2*d+1),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at he
  omega

/-- Restriction of the complex sample to a real-linear map. -/
def sampleMap (q : Slot d → ℂ) (z : Fin (2*d+1)) (l : Fin 3) : CMat d →ₗ[ℝ] ℂ where
  toFun A := sample q A z l
  map_add' A B := by
    simp [sample,mul_add,ite_add_ite,← Finset.sum_add_distrib]
  map_smul' a A := by
    simp [sample,Finset.smul_sum,smul_ite,mul_left_comm]

theorem budget_three (d p z : ℕ) : budget d p z ≤ 3 := by
  unfold budget
  split_ifs <;> decide

def bandForm (q : Slot d → ℂ) (a : BandIndex d p) : Mat (d+1) →ₗ[ℝ] ℝ :=
  (Complex.reLm + Complex.imLm).comp
    ((sampleMap q a.1 ⟨a.2.val,a.2.isLt.trans_le (budget_three _ _ _)⟩).comp (toBands d))


/-- The opposite tests on a conjugate pair give the sum and difference of
the real and imaginary parts, including for the central fixed band. -/
theorem valid_of_bandForm (hp : 0 < p) (hd : p < d)
    (q : Slot d → ℂ) (hq : ∀ s, q (flip s) = star (q s))
    (X : Mat (d+1)) (h : ∀ a : BandIndex d p, bandForm q a X = 0) :
    Valid p q (toBands d X) := by
  have hf (z : Fin (2*d+1)) (l : Fin 3) (hl : l.val < budget d p z.val) :
      (sample q (toBands d X) z l).re + (sample q (toBands d X) z l).im = 0 :=
    h ⟨z,⟨l.val,hl⟩⟩
  intro z l hl
  have h1 := hf z l hl
  have h2 := hf z.rev l (by rwa [rev_budget hp hd])
  rw [reverse_sample q hq _ (toBands_reality X),Complex.star_def,
    Complex.conj_re,Complex.conj_im] at h2
  apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> linarith

/-- An explicit list of real trace probes extracted from the coefficient array. -/
def bandProbes (hp : 0 < p) (hd : p < d) (q : Slot d → ℂ) :
    Fin (4*(d+1)-5) → Mat (d+1) :=
  probes (LinearMap.pi fun i => bandForm q ((Fintype.equivFinOfCardEq (band_count hp hd)).symm i))

theorem bandProbes_uniform (hp : 0 < p) (hd : p < d)
    (q : Slot d → ℂ) (hq : ∀ s, q (flip s) = star (q s))
    (h : ∀ A : CMat d, A.rank ≤ 2 → Valid p q A →
      (∀ i j, A i.rev j.rev = star (A i j)) → A = 0) :
    Uniform 1 (bandProbes hp hd q) := by
  apply (uniform_iff _).mpr
  intro X hX hz
  rw [bandProbes,measure_probes] at hz
  have hf : ∀ a : BandIndex d p, bandForm q a X = 0 := by
    intro a
    have ha := congrFun hz (Fintype.equivFinOfCardEq (band_count hp hd) a)
    simpa only [LinearMap.pi_apply,Equiv.symm_apply_apply,Pi.zero_apply] using ha
  apply toBands_injective d
  rw [map_zero]
  exact h _ (toBands_rank hX) (valid_of_bandForm hp hd q hq X hf) (toBands_reality X)

/-- Kernel avoidance for signed-band tests implies a one-measurement gain. -/
theorem realize {d p : ℕ} (hp : 0 < p) (hd : p < d)
    (q : Slot d → ℂ) (hq : ∀ s, q (flip s) = star (q s))
    (h : ∀ A : CMat d, A.rank ≤ 2 → Valid p q A →
      (∀ i j, A i.rev j.rev = star (A i j)) → A = 0) :
    mu (d+1) 1 ≤ 4*(d+1)-5 :=
  mu_le ⟨bandProbes hp hd q,bandProbes_uniform hp hd q hq h⟩

#print axioms toBands_reality
#print axioms toBands_injective
#print axioms toBands_rank
#print axioms reverse_sample
#print axioms band_count
#print axioms valid_of_bandForm
#print axioms bandProbes_uniform
#print axioms realize

end RA17.Bands

