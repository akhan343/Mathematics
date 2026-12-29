module

public import RA17.C3.Defs
public import RA17.Bands.Reality
public import RA17.Bands.Generic

/-!
# Real trace probes from conjugate band tests

Reversal preserves every
quota. The coordinates of the resulting real map recover both parts of
every complex equation when the input has the prescribed reality.
-/

@[expose] public section
noncomputable section
namespace RA17.C3
variable {D : ℕ}

/-- Generate all test coefficients simultaneously, with two free
coordinates reserved for normalizing the active bands. -/
theorem generic (D : ℕ) :
    ∃ (q : Key D → ℂ) (a b : ℂ), (∀ s, q (reflect s) = star (q s)) ∧
      AlgebraicIndependent ℚ (Sum.elim q (fun x : Bool => if x then a else b)) := by
  obtain ⟨x,hx⟩ := Bands.Generic.independent_reals (Key D ⊕ Bool)
  let s : Key D ⊕ Bool → Key D ⊕ Bool := Sum.map reflect id
  have hs : Function.Involutive s := by
    rintro (⟨i,j,k⟩|b)
    · simp [s,reflect]
    · rfl
  let y : Key D ⊕ Bool → ℂ := fun i => x i
  have hy : AlgebraicIndependent ℚ y :=
    hx.map' (f := Complex.ofRealHom.toRatAlgHom) Complex.ofReal_injective
  let v (i) := y i + y (s i) + Complex.I * (y i - y (s i))
  refine ⟨fun i => v (.inl i),v (.inr true),v (.inr false),?_,?_⟩
  · intro i
    change v (s (.inl i)) = star (v (.inl i))
    simp only [v,hs _,y,Complex.star_def,map_add,map_sub,map_mul,Complex.conj_ofReal,
      Complex.conj_I]
    ring
  · have he : Sum.elim (fun i => v (.inl i))
        (fun b : Bool => if b then v (.inr true) else v (.inr false)) = v := by
      funext i
      rcases i with _|(_|_) <;> rfl
    rw [he]
    exact Bands.Generic.mix _ hs y hy

theorem toBands_rank {k : ℕ} {X : Mat (D+1)} (hX : X.rank ≤ k) :
    (Bands.toBands D X).rank ≤ k := by
  obtain ⟨L,R,rfl⟩ := (rank_le_iff X).mp hX
  let U : Matrix (I D) (Fin k) ℂ := Matrix.of fun i a =>
    ⟨L i a + L i.rev a, L i a - L i.rev a⟩
  let V : Matrix (Fin k) (I D) ℂ := Matrix.of fun a j =>
    ⟨(R a j + R a j.rev)/2, (R a j - R a j.rev)/2⟩
  refine (Matrix.rank_le_iff_exists_eq_mul _ k).mpr ⟨U,V,?_⟩
  apply Matrix.ext
  intro i j
  apply Complex.ext <;>
    simp [Bands.toBands,Matrix.mul_apply,U,V,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

theorem reverse_quota (z : Z D) : quota z.rev = quota z := by
  have he : off z.rev = off z := by
    simp only [off,Nat.dist,Fin.val_rev]
    omega
  rw [quota,quota,he]

theorem quota_bound (z : Z D) : quota z ≤ D+1 := by
  unfold quota
  omega

/-- Reversing a signed band conjugates each sample. -/
theorem reverse_sample (q : Key D → ℂ) (hq : ∀ s, q (reflect s) = star (q s))
    (A : Bands.CMat D) (ha : ∀ i j, A i.rev j.rev = star (A i j))
    (z : Z D) (l : I D) :
    sample q A z.rev l = star (sample q A z l) := by
  symm
  simp only [sample,star_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  have hs : idx i.rev j.rev = z.rev ↔ idx i j = z := by
    simp only [Fin.ext_iff,idx,Fin.val_rev]
    omega
  have hc : q (z.rev,l,i.rev) = star (q (z,l,i)) := hq (z,l,i)
  change star (if idx i j = z then q (z,l,i) * A i j else 0) =
    if idx i.rev j.rev = z.rev then q (z.rev,l,i.rev) * A i.rev j.rev else 0
  simp only [hs,hc,ha]
  split <;> simp [star_mul,mul_comm]

abbrev BandIndex (D : ℕ) := Σ z : Z D, Fin (quota z)

theorem band_count (D : ℕ) :
    Fintype.card (BandIndex D) = need (D := D) Finset.univ := by
  simp only [BandIndex,Fintype.card_sigma,Fintype.card_fin,need]

def sampleMap (q : Key D → ℂ) (z : Z D) (l : I D) : Bands.CMat D →ₗ[ℝ] ℂ where
  toFun A := sample q A z l
  map_add' A B := by
    simp [sample,mul_add,ite_add_ite,← Finset.sum_add_distrib]
  map_smul' a A := by
    simp [sample,Finset.smul_sum,smul_ite,mul_left_comm]

def bandForm (q : Key D → ℂ) (a : BandIndex D) : Mat (D+1) →ₗ[ℝ] ℝ :=
  (Complex.reLm + Complex.imLm).comp
    ((sampleMap q a.1 ⟨a.2.val,a.2.isLt.trans_le (quota_bound _)⟩).comp (Bands.toBands D))

theorem valid_of_bandForm (q : Key D → ℂ) (hq : ∀ s, q (reflect s) = star (q s))
    (X : Mat (D+1)) (h : ∀ a : BandIndex D, bandForm q a X = 0) :
    Valid q (Bands.toBands D X) := by
  have hf (z : Z D) (l : I D) (hl : l.val < quota z) :
      (sample q (Bands.toBands D X) z l).re + (sample q (Bands.toBands D X) z l).im = 0 :=
    h ⟨z,⟨l.val,hl⟩⟩
  intro z l hl
  have h1 := hf z l hl
  have h2 := hf z.rev l (by rwa [reverse_quota])
  rw [reverse_sample q hq _ (Bands.toBands_reality X),Complex.star_def,
    Complex.conj_re,Complex.conj_im] at h2
  apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> linarith

/-- Real trace probes including one coordinate for each active slot. -/
def bandProbes (q : Key D → ℂ) : Fin (need (D := D) Finset.univ) → Mat (D+1) :=
  probes (LinearMap.pi fun i => bandForm q ((Fintype.equivFinOfCardEq (band_count D)).symm i))

theorem bandProbes_uniform (r : ℕ) (hr : 2*r = D-2) (q : Key D → ℂ) (hq : ∀ s, q (reflect s) = star (q s))
    (h : ∀ A : Bands.CMat D, A.rank ≤ D-2 → Valid q A →
      (∀ i j, A i.rev j.rev = star (A i j)) → A = 0) :
    Uniform r (bandProbes q) := by
  apply (uniform_iff _).mpr
  intro X hX hz
  rw [bandProbes,measure_probes] at hz
  have hf : ∀ a : BandIndex D, bandForm q a X = 0 := by
    intro a
    have ha := congrFun hz (Fintype.equivFinOfCardEq (band_count D) a)
    simpa only [LinearMap.pi_apply,Equiv.symm_apply_apply,Pi.zero_apply] using ha
  apply Bands.toBands_injective D
  rw [map_zero]
  rw [hr] at hX
  exact h _ (toBands_rank hX) (valid_of_bandForm q hq X hf) (Bands.toBands_reality X)

theorem realize (r : ℕ) (hr : 2*r = D-2) (q : Key D → ℂ) (hq : ∀ s, q (reflect s) = star (q s))
    (h : ∀ A : Bands.CMat D, A.rank ≤ D-2 → Valid q A →
      (∀ i j, A i.rev j.rev = star (A i j)) → A = 0) :
    mu (D+1) r ≤ need (D := D) Finset.univ :=
  mu_le ⟨bandProbes q,bandProbes_uniform r hr q hq h⟩

#print axioms generic
#print axioms toBands_rank
#print axioms reverse_quota
#print axioms quota_bound
#print axioms reverse_sample
#print axioms band_count
#print axioms valid_of_bandForm
#print axioms bandProbes_uniform
#print axioms realize

end RA17.C3

