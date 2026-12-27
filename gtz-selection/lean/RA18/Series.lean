module
public import RA18.SeriesMerge
@[expose] public section
/-! Series and parallel extensions, starting also from arbitrary rank two.
The equality assertion applies to every full rank choice. -/
open Matrix Finset
noncomputable section
namespace RA18.Series
open Contact Cuts Equality
variable {ι κ : Type} [Fintype ι] [Fintype κ] {r k : ℕ}
variable {A : Frame ι r} {B : Frame κ r} {f : κ → ι} {w : κ → ℝ}


theorem Exact.weighted (h : Exact A) (ha : full A) {u : ι → ℝ} (hp : ∀ i, 0 < u i)
    (hm : mass u ≤ 1) : Weighted A u := by
  by_contra hf
  have he : Feasible A u := by
    refine ⟨fun i => (hp i).le,hm,fun S => ?_⟩
    by_contra! hn
    apply hf
    refine ⟨S.val,S.property.le,fun x => ?_⟩
    by_cases h0 : x = 0
    · simp [h0]
    exact (hn x h0).le
  have hm1 := (h.apply ha hp he).1
  obtain ⟨v,hv,hl⟩ := shrink A u hp hm1 hf
  have hi : 0 < Fintype.card ι := by
    by_contra! hz
    have h0 := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    simp [mass] at hm1
  obtain ⟨hs,_,hsum⟩ := inflation hi hv hl
  let b i := (v i + inflate v i)/2
  have hb (i) : v i < b i := by unfold b;linarith [hs i]
  have ht : mass b < 1 := by
    unfold mass b
    rw [← sum_div,sum_add_distrib,hsum]
    unfold mass at hl
    linarith
  have hfb : Feasible A b := by
    refine ⟨fun i => (hv.1 i).trans (hb i).le,ht.le,fun S => ?_⟩
    obtain ⟨x,hx,he'⟩ := hv.2.2 S
    exact ⟨x,hx,he'.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (hb i).le (sq_nonneg _))⟩
  exact ht.ne (h.apply ha (fun i => (hv.1 i).trans_lt (hb i)) hfb).1

inductive Built : {ι : Type} → [Fintype ι] → {r : ℕ} → Frame ι r → Prop where
  | one {ι : Type} [Fintype ι] (D : Frame ι 1) : Built D
  | two {ι : Type} [Fintype ι] (D : Frame ι 2) : Built D
  | rows {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ} {A : Frame ι r} {f : κ → ι} (ha : Built A) (hs : Function.Surjective f) : Built (repeatRows A f)
  | scale {ι : Type} [Fintype ι] {r : ℕ} {A : Frame ι r} {D : Frame ι r} (ha : Built A) (hs : Scaled A D) : Built D
  | dual {ι : Type} [Fintype ι] {r k : ℕ} {A : Frame ι r} {C : Frame ι k} (ha : Built A) (hn : Fintype.card ι = r+k)
      (hm : 2 ≤ Fintype.card ι) (hf : full A) (ho : Cᵀ * A = 0) : Built C

theorem Built.exact (h : Built A) : Exact A := by
  induction h with
  | one D => exact Exact.one D
  | two D => exact Exact.two D
  | rows _ hs ih => exact ih.repeatRows hs
  | scale _ hs ih => exact fun D hD => ih D (hs.trans hD)
  | dual _ hn hm hf ho ih => exact ih.dual hn hm hf ho

theorem Built.select (h : Built A) (ha : full A) {u : ι → ℝ} (hp : ∀ i, 0 < u i)
    (hm : mass u ≤ 1) : Weighted A u := h.exact.weighted ha hp hm

theorem Built.equality (h : Built A) (ha : full A) {u : ι → ℝ} (hp : ∀ i, 0 < u i)
    (hf : Feasible A u) :
    mass u = 1 ∧ ∀ S : Finset ι, S.card = r → RowBasis A S →
      Paid A u S ∧ Blocked A u S := by
  obtain ⟨he,hk⟩ := h.exact.apply ha hp hf
  exact ⟨he,fun S hs hb => ⟨hk S hs hb,hf.2.2 ⟨S,hs⟩⟩⟩

#print axioms Built.select
#print axioms Built.equality
end RA18.Series
