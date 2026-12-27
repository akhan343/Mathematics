module
public import RA18.SwitchSize
@[expose] public section
/-! A cut test for arbitrary cardinalities. A small total degree outside
a set forces that set to dominate strictly, even when it is rectangular. -/
open Matrix Finset Filter Topology
open scoped Classical
noncomputable section
namespace RA18.Contact
variable {n r : ℕ} {A : Frame (Fin n) r} {w : Fin n → ℝ}


theorem Extremal.cut (ha : Extremal A w) (T : Finset (Fin n))
    (x : Fin r → ℝ) (hx : x ≠ 0) (hc : sample A T x ≤ cost A w x) :
    n + (r-1) * (Tᶜ.card-1) ≤ ∑ i ∈ Tᶜ, degree A w i := by
  obtain ⟨p,h⟩ := Switch.cut_setup ha T x hx hc
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! hh
    exact hx (funext hh)
  have hk := LinearMap.finrank_le_finrank_of_injective (Switch.injective h j hj)
  simp only [Switch.Param,Switch.Out,Frame,Module.finrank_matrix,Module.finrank_pi,
    Module.finrank_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    card_erase_of_mem (mem_univ j),card_univ,Module.finrank_self,mul_one,
    Switch.Swaps,Fintype.card_sigma] at hk
  have hr : 0 < r := Nat.zero_lt_of_lt j.isLt
  obtain ⟨i,hi,_⟩ := Switch.active_anchor ha.rank h.valid hx h.ref
  have hp : 0 < Tᶜ.card := card_pos.mpr ⟨i,mem_compl.mpr hi⟩
  have h0 : T.card + Tᶜ.card = n := by simp
  have he : n*r = T.card*r + Tᶜ.card*r := by rw [← Nat.add_mul,h0]
  rw [← exchange_out]
  have hm : r*Tᶜ.card + 1 = (r-1)*(Tᶜ.card-1) + r + Tᶜ.card := by
    have hr' : r-1+1 = r := by omega
    have ht' : Tᶜ.card-1+1 = Tᶜ.card := by omega
    nth_rw 1 [← hr',← ht']
    rw [Nat.add_mul,Nat.mul_add,one_mul,mul_one]
    omega
  rw [Nat.mul_comm r _] at hm
  omega

theorem Extremal.cut_strict (ha : Extremal A w) (T : Finset (Fin n))
    (hc : (∑ i ∈ Tᶜ, degree A w i) < n + (r-1) * (Tᶜ.card-1)) :
    ∀ x, x ≠ 0 → cost A w x < sample A T x := by
  intro x hx
  exact lt_of_not_ge fun h => hc.not_ge (ha.cut T x hx h)

#print axioms Extremal.cut
#print axioms Extremal.cut_strict
end RA18.Contact
