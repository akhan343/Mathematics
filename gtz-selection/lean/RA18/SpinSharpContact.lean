module
public import RA18.SpinSharpIco
public import RA18.Attainment
@[expose] public section
/-! The equiangular frame forced by equality has no contact at the root. -/
open Matrix Finset
noncomputable section
namespace RA18.Fourth.Spin.Sharp

private lemma nonsingular (a x y z : ℝ) (ha : 2 ≤ a) (hu : a ≤ 21/10)
    (hx : x^2 = 9/5) (hy : y^2 = 9/5) (hz : z^2 = 9/5) :
    a^3-a*(x^2+y^2+z^2)+2*x*y*z ≠ 0 := by
  intro he
  have h : 2*x*y*z = 27/5*a-a^3 := by
    rw [hx,hy,hz] at he
    linarith only [he]
  have h' := congrArg (fun t => t^2) h
  rw [mul_pow,mul_pow,mul_pow,hx,hy,hz] at h'
  have hp : 0 < (a^2-9/5)^2*(36/5-a^2) := by
    have hs : 0 < a^2-9/5 := by nlinarith only [ha]
    exact mul_pos (sq_pos_of_pos hs) (by nlinarith only [ha,hu])
  linarith only [hp,h']

private lemma zero_component (a x y z p q r : ℝ) (ha : 2 ≤ a) (hu : a ≤ 21/10)
    (hx : x^2 = 9/5) (hy : y^2 = 9/5) (hz : z^2 = 9/5)
    (hp : a*p+x*q+y*r = 0) (hq : x*p+a*q+z*r = 0) (hr : y*p+z*q+a*r = 0) :
    p = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left (nonsingular a x y z ha hu hx hy hz)
  linear_combination (a^2-z^2)*hp + (y*z-a*x)*hq + (x*z-a*y)*hr

theorem no_contact {ι : Type} (A : Frame ι 3) (hl : ∀ i, A i ⬝ᵥ A i = 3)
    (he : ∀ i j, i ≠ j → (A i ⬝ᵥ A j)^2 = 9/5)
    (t : ℝ) (ht : 9/10 ≤ t) (ht' : t ≤ 1) (S : Finset ι)
    (hs : S.card = 3) (v : J → ℝ) (hv : v ≠ 0) :
    Volume.realGram A S *ᵥ v ≠ t • v := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hs
  intro h
  have hvv (u : J → ℝ) : vecMulVec u u *ᵥ v = (u ⬝ᵥ v) • u := by
    ext l
    simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp [Volume.realGram,hij,hik,hjk,add_mulVec,hvv] at h
  have hi := congrArg (fun z => A i ⬝ᵥ z) h
  have hj := congrArg (fun z => A j ⬝ᵥ z) h
  have hk := congrArg (fun z => A k ⬝ᵥ z) h
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hl,
    dotProduct_comm (A j) (A i),dotProduct_comm (A k) (A i),
    dotProduct_comm (A k) (A j)] at hi hj hk
  have h₀ : 2 ≤ 3-t := by linarith only [ht']
  have h₁ : 3-t ≤ 21/10 := by linarith only [ht]
  have h₂ : A i ⬝ᵥ v = 0 := zero_component _ _ _ _ _ (A j ⬝ᵥ v) (A k ⬝ᵥ v)
    h₀ h₁ (he i j hij) (he i k hik) (he j k hjk)
    (by linarith only [hi]) (by linarith only [hj]) (by linarith only [hk])
  have h₃ : A j ⬝ᵥ v = 0 := zero_component _ _ _ _ _ (A i ⬝ᵥ v) (A k ⬝ᵥ v)
    h₀ h₁ (he i j hij) (he j k hjk) (he i k hik)
    (by linarith only [hj]) (by linarith only [hi]) (by linarith only [hk])
  have h₄ : A k ⬝ᵥ v = 0 := zero_component _ _ _ _ _ (A i ⬝ᵥ v) (A j ⬝ᵥ v)
    h₀ h₁ (he i k hik) (he j k hjk) (he i j hij)
    (by linarith only [hk]) (by linarith only [hi]) (by linarith only [hj])
  have hm : t • v = 0 := by simpa only [h₂,h₃,h₄,zero_smul,add_zero] using h.symm
  exact (smul_ne_zero (by linarith only [ht] : t ≠ 0) hv) hm

#print axioms no_contact
end RA18.Fourth.Spin.Sharp
