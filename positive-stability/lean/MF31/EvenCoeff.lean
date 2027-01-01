module

public import MF31.OddCoeff
import all MF31.OddCoeff

/-! A second coefficient comparison for monic real Hurwitz polynomials. -/

@[expose] public section
namespace MF31.Conditional
open Polynomial FOWTCert
noncomputable section

private structure More (p : ℝ[X]) : Prop where
  two : ∀ j, p.coeff (j+2) ≤ p.coeff 2 * p.coeff j
  even : ∀ j, Odd j → p.coeff 1 * p.coeff (j+1) ≤ p.coeff 2 * p.coeff j

private theorem more_one : More 1 := by
  constructor <;> intro j <;> simp [coeff_one]

set_option maxHeartbeats 800000 in
private theorem more_mul {p : ℝ[X]} {a b : ℝ} {d k : ℕ} (h : Good p d)
    (h' : More p) (ha : 0 < a) (hb : k = 1 ∧ b = 0 ∨ k = 2 ∧ 0 < b) :
    More (p * block a b) := by
  have hn : 0 ≤ b := by rcases hb with ⟨_,rfl⟩|⟨_,h'⟩ <;> positivity
  have h0 := good_mul h ha hb
  have h1 : (p * block a b).coeff 1 = p.coeff 1 + a := by
    simp only [block, mul_add, mul_one, ← mul_assoc,coeff_add,coeff_mul_X_pow',coeff_mul_X,
      coeff_mul_C,h.zero]
    simp
  have h2 : (p * block a b).coeff 2 = p.coeff 2 + a*p.coeff 1 + b := by
    simpa [h.zero] using block_mul p a b 0
  constructor
  · rintro (_|j)
    · simp [h0.zero]
    cases j with
    | zero => simpa [mul_comm] using h0.weak 2 (by decide)
    | succ j =>
      rw [h2,show j+1+1 = j+2 by omega,block_mul,block_mul]
      have ht := mul_nonneg (add_nonneg (mul_nonneg ha.le (h.nn 1)) hn) (h0.nn (j+2))
      rw [block_mul] at ht
      linarith only [h'.two (j+2),mul_le_mul_of_nonneg_left (h'.two (j+1)) ha.le,
        mul_le_mul_of_nonneg_left (h'.two j) hn,ht]
  intro j hj
  rcases show j = 1 ∨ 3 ≤ j by rw [Nat.odd_iff] at hj;omega with rfl|hj'
  · rw [show 1+1=2 by rfl,mul_comm]
  obtain ⟨i,rfl⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
  have hi : Odd i := by rw [Nat.odd_iff] at *;omega
  have hiev : Even (i+1) := by rw [Nat.even_iff];rw [Nat.odd_iff] at hi;omega
  rw [h1,h2,show i+2+1=i+1+2 by omega,block_mul,block_mul]
  have ht := mul_le_mul_of_nonneg_left (h'.two (i+1)) ha.le
  have hu := mul_le_mul_of_nonneg_left (h.weak (i+1) hiev) (sq_nonneg a)
  have hv := mul_le_mul_of_nonneg_left (h'.even i hi) hn
  have hx := mul_nonneg (mul_nonneg (mul_nonneg (h.nn 1) ha.le) hn) (h.nn i)
  have hy := mul_nonneg hn (h.nn (i+2))
  have hz := mul_nonneg (sq_nonneg b) (h.nn i)
  linarith only [h'.even _ hj, ht,hu,hv,hx,hy,hz]

private theorem more_hurwitz (p : ℝ[X]) (hm : p.Monic) (hs : IsHurwitz p) :
    More p.reverse := by
  by_cases hd : p.natDegree = 0
  · have ht := hm.coeff_natDegree
    rw [hd] at ht
    have he : p = 1 := by rw [eq_C_of_natDegree_eq_zero hd,ht,map_one]
    have hr : reverse (1 : ℝ[X]) = 1 := by simpa using (reverse_C (1 : ℝ))
    simpa [he,hr] using more_one
  obtain ⟨q,hq,hi,r,hp⟩ := exists_monic_irreducible_factor p
    (fun hu => hd (natDegree_eq_zero_of_isUnit hu))
  subst p
  have hr := hq.of_mul_monic_left hm
  have hqr : IsHurwitz q := ⟨hq.ne_zero,fun z hz => hs.2 z (by rw [map_mul,hz,zero_mul])⟩
  have hrr : IsHurwitz r := ⟨hr.ne_zero,fun z hz => hs.2 z (by rw [map_mul,hz,mul_zero])⟩
  obtain ⟨a,b,ha,hb,he⟩ := step hq hqr hi
  rw [mul_comm,reverse_mul_of_domain,he]
  exact more_mul (good_hurwitz r hr hrr) (more_hurwitz r hr hrr) ha hb
termination_by p.natDegree
decreasing_by
  rw [hp,natDegree_mul hq.ne_zero hr.ne_zero]
  have := hi.natDegree_pos
  omega

theorem even_coeff_bound (p : ℝ[X]) (hm : p.Monic) (hs : IsHurwitz p) (j : ℕ)
    (ho : Odd j) (hl : j+1 ≤ p.natDegree) :
    p.coeff (p.natDegree-1) * p.coeff (p.natDegree-(j+1)) ≤
    p.coeff (p.natDegree-2) * p.coeff (p.natDegree-j) := by
  have h := (more_hurwitz p hm hs).even j ho
  rw [Nat.odd_iff] at ho
  rwa [coeff_reverse,coeff_reverse,coeff_reverse,coeff_reverse,revAt_le hl,
    revAt_le (by omega : 1 ≤ p.natDegree),revAt_le (by omega : 2 ≤ p.natDegree),
    revAt_le (by omega : j ≤ p.natDegree)] at h

end
end MF31.Conditional
#print axioms MF31.Conditional.even_coeff_bound
