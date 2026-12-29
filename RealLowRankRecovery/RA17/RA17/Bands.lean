import RA17.Bands.Chains
import RA17.Bands.Count
import RA17.Bands.Generic
import RA17.Bands.Chart
import RA17.Bands.Reality
import RA17.Bands.Extreme
import RA17.Bands.Rescale

/-!
# A uniform rank-one saving outside the odd-degree sizes

Here d is one less than the matrix order. Test every signed band of
the array after a fixed complex coordinate change. A dyadic exceptional
band saves two real tests, and the central band uses one extra.
-/
namespace RA17.Bands
open Finset

theorem avoidance {d p : ℕ} (hp : 0 < p) (hd : p < d) (hd' : d < 2*p)
    (hp' : ∃ k : ℕ, p = 2^k) {q : Slot d → ℂ} {a b : ℂ}
    (hq : AlgebraicIndependent ℚ (Sum.elim q (fun x : Bool => if x then a else b)))
    (A : CMat d) (hr : A.rank ≤ 2) (hv : Valid p q A)
    (hc : ∀ i j, A i.rev j.rev = star (A i j)) : A = 0 := by
  by_contra ha
  have hqi : AlgebraicIndependent ℚ q := hq.comp Sum.inl Sum.inl_injective
  obtain ⟨hr',h1,h2,hmax⟩ := extremes hp hd q hqi A hr hv hc ha
  have h3 : 0 ∉ supp A := by
    intro h
    obtain ⟨i,j,x,y,_,_,hij,hxy,hne⟩ := hmax _ h
    omega
  have h4 : 2*d ∉ supp A := by
    intro h
    obtain ⟨i,j,x,y,_,_,hij,hxy,hne⟩ := hmax _ h
    omega
  obtain ⟨B,hB,hvB,hs,he,haB,hbB⟩ := rescale hp hd q A hr' hv h1 h2 a b
    (hq.ne_zero (.inr true)) (hq.ne_zero (.inr false))
  obtain ⟨I,J,f,g,S,hI,hJ,hpos,hcard,hS⟩ := chart B hB
  have hok (i j) := (he i j).symm.trans (hpos i j)
  have hi := chains hd' hp' I J f g (supp A) hI hJ (by
    intro z
    rw [mem_supp]
    constructor
    · rintro ⟨i,j,hij,rfl⟩
      obtain ⟨h,k,l⟩ := (hok i j).mp hij
      exact ⟨i,h,j,k,l,rfl⟩
    · rintro ⟨i,h,j,k,l,rfl⟩
      exact ⟨i,j,(hok i j).mpr ⟨h,k,l⟩,rfl⟩) (by
    intro z hz
    obtain ⟨i,j,x,y,hij,hxy,hi,hx,hne⟩ := hmax z hz
    obtain ⟨u,v,w⟩ := (hok i j).mp hij
    obtain ⟨o,r,s⟩ := (hok x y).mp hxy
    exact ⟨i,u,j,v,x,o,y,r,w,s,hi,hx,hne⟩) h1 h2 hd.le
  have hl := lower_count hp hd hq hvB (hs.symm ▸ h1) (hs.symm ▸ h2)
    (hs.symm ▸ h3) (hs.symm ▸ h4) haB hbB S hS
  rw [hs] at hl
  split at hl
  · omega
  · next h => have := hi.2 h; omega

theorem gain_between {d p : ℕ} (hp : 0 < p) (hd : p < d) (hd' : d < 2*p)
    (hp' : ∃ k : ℕ, p = 2^k) : mu (d+1) 1 ≤ 4*(d+1)-5 := by
  obtain ⟨q,a,b,hs,hq⟩ := generic d
  exact realize hp hd q hs (avoidance hp hd hd' hp' hq)

theorem rank_one_gain (d : ℕ) (hd : 2 ≤ d) (h : ¬ ∃ j : ℕ, d-1 = 2^j) :
    mu d 1 ≤ 4*d-5 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Nat.succ_sub_one] at h
  have hl := Nat.pow_log_le_self 2 (by omega : d ≠ 0)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  rw [pow_succ,mul_comm] at hu
  exact gain_between (by positivity) (lt_of_le_of_ne hl (fun he => h ⟨_,he.symm⟩))
    hu ⟨_,rfl⟩

theorem mu_seven : mu 7 1 ≤ 23 :=
  gain_between (d:=6) (p:=4) (by decide) (by decide) (by decide) ⟨2,rfl⟩

theorem mu_ten : mu 10 1 ≤ 35 :=
  gain_between (d:=9) (p:=8) (by decide) (by decide) (by decide) ⟨3,rfl⟩

#print axioms avoidance
#print axioms gain_between
#print axioms rank_one_gain
#print axioms mu_seven
#print axioms mu_ten
end RA17.Bands
