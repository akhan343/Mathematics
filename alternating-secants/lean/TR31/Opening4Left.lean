module
public import TR31.Opening4Check
public import TR31.FourBlockStep
public import TR31.FourBlockAllow
public import TR31.FourTrail

/-! # The degree-four side of an opening, allowing excess at the first cut -/
@[expose] public section
namespace TR31.Opening4
open FourBlock
open Forest.Quartic (Inputs)

variable {s : State} {c : Cut} {d : ℕ}

theorem sweep_sound (inp : Inputs) {js : List ℕ}
    (hc : sweep s js) : (L s).Independent := by
  obtain ⟨hs,hn,ht⟩ := sweep_ok hc
  apply inp.sweep.run inp.cubic hs
  have hv := valid_L (s:=tail s (js.map read)) (by omega)
  rw [← sizes_L] at ht
  exact arithmetic_prefix hv ht

lemma lines {n y w b z t h r : ℕ} (d : ℕ)
    (hl : (R n y w b (z-d) t h).lower r) : (R n y w b z t h).lower r := by
  have he : z = z-d+(z-(z-d)) := by omega
  rw [Node.lower_iff,R,Node.spaces_eq] at hl ⊢
  apply Orbit.Preserves.good _ hl
  unfold Node.blocks
  conv => rhs; lhs; rhs; rw [he,List.replicate_add]
  apply Orbit.Preserves.append _ (Orbit.Preserves.refl _)
  apply Orbit.Preserves.append (Orbit.Preserves.refl _)
  simpa only [List.append_nil] using
    (Orbit.Preserves.refl (List.replicate (z-d) (Binary.masks 3 n [Node.full 3]))).append
    (Orbit.Preserves.nil (List.replicate (z-(z-d)) (Binary.masks 3 n [Node.full 3])))

lemma right_lower (inp : Inputs) (hc : initial s c d) :
    (rightChild s c).lower (counts s c d) := by
  have h := (Bool.and_eq_true_iff.mp hc).2
  have hi := right inp.cubic (check_right h)
  rw [Node.Independent,weight_R] at hi
  rw [counts,rwgt_eq]
  exact lines d hi

lemma mix {r r' : ℕ} (hc : initial s c d) (hf : s.f=0)
    (hl : (L (next s c)).lower r) (hr : (rightChild s c).lower r') :
    (L s).lower (r+r') := by
  simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hn,hi,hj,hx⟩,_⟩ := hc
  rw [← split_left hn] at hl
  rw [← split_right hn] at hr
  have he : (split s c).axes.length = (L s).extra.length := by
    by_cases h : s.h = 0 <;> simp [split,L,Node.addRun,h]
  have ha : ∀ i ∈ (split s c).axes, i < s.n := by
    by_cases h : s.h = 0 <;> simp [split,h]; omega
  have hv : (L s).Valid := valid_L (by omega)
  rw [Node.lower_iff] at hl hr ⊢
  obtain ⟨n,A,B,f,h⟩ := s
  dsimp only at hn hi hj hf
  subst f
  cases n with
  | zero => omega
  | succ n =>
    have hs := Node.split_main (p:=3) (n:=n) (t:=A) (s:=B) (b:=0) (f:=0)
      (c:=split ⟨n+1,A,B,0,h⟩ c) (by decide) (by omega) hi hj le_rfl hx
      (Nat.zero_le _) (Or.inr (by decide)) (Or.inl rfl) he ha hv.2.2
    exact hs.good hl hr

theorem left_lower (inp : Inputs) {js : List ℕ} (hf : s.f = 0)
    (hc : initial s c d) (hs : sweep (next s c) js) :
    (L s).lower (lw (next s c) + counts s c d) := by
  apply mix hc hf _ (right_lower inp hc)
  rw [lw_eq,← weight_L]
  exact sweep_sound inp hs

#print axioms left_lower
end TR31.Opening4
