module

public import MF31.Frame

@[expose] public section
namespace MF31.Cube
noncomputable section
open Function
open CharTwo
variable {m : ℕ}

variable {F : Point m → Point m}

theorem side_step (h : Witness F) (n k r : ℕ) (hr : r ≠ 0) (hk : k+r = m+1)
    (c : Cell m) (hc : Frame r c) :
    D (mesh n (co F k)) c = along (ys m) (mesh n (co F k)) c := by
  have e (j i : Axis m) (hj : Z j) (hi : Z i) (hne : i ≠ j) (g : Seg → Seg) (hg : Face g) :
      mesh n (co F k) (tr j g c) = 0 := by
    obtain ⟨hu,hw,hd⟩ := hc.side hj hg
    have ht : k < m+2 := by omega
    rw [mesh_side h n k ht hu hw (by omega), profile]
    split
    case isFalse => rfl
    next hp =>
      exfalso
      have eq : Finset.Iio (idx m k) = active (tr j g c) := by
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          have h' := hp.1 a (show a < idx m k from Finset.mem_Iio.mp ha)
          exact active_iff.mpr (ne_of_lt (h'.1.trans h'.2))
        · rw [Fin.card_Iio,idx_val ht]; omega
      have hi' : i ∈ active (tr j g c) := by norm_num [tr_other hne,hc.free i hi]
      rw [← eq,Finset.mem_Iio,Fin.lt_def,idx_val ht] at hi'
      unfold Z at hi
      omega
  have ne : (za : Axis m) ≠ zb := by simp [za,zb]
  have a : Z (za : Axis m) := le_rfl
  have b : Z (zb : Axis m) := Nat.le_succ m
  rw [D_split,d,d,e zb za b a ne lo (.inl rfl),e zb za b a ne hi (.inr rfl),
    e za zb a b ne.symm lo (.inl rfl),e za zb a b ne.symm hi (.inr rfl)]
  simp

theorem side_top (h : Witness F) (n : ℕ) :
    D (mesh n (co F (m+1))) whole = 1 + along (ys m) (mesh n (co F (m+1))) whole := by
  have e (i : Axis m) (hi : Z i) (g : Seg → Seg) (hg : Face g) :
      mesh n (co F (m+1)) (tr i g whole) = profile zb (tr i g whole) := by
    obtain ⟨hu,hw,hd⟩ := first_frame.side hi hg
    have ht : m+1 < m+2 := by omega
    rw [mesh_side h n (m+1) ht hu hw (by omega),
      show idx m (m+1) = zb by exact Fin.ext (idx_val ht)]
  have a : Z (za : Axis m) := le_rfl
  have b : Z (zb : Axis m) := Nat.le_succ m
  have ha (g : Seg → Seg) (hg : Face g) : ¬Prefix (m+1) (tr (za : Axis m) g whole) := by
    intro hp
    have t := hp za (Nat.lt_succ_self m)
    rcases hg with rfl|rfl <;> norm_num [Cross,whole,lo,hi] at t
  have hb (g : Seg → Seg) : Prefix (m+1) (tr (zb : Axis m) g whole) := by
    intro i hi
    rw [tr_other (ne_of_lt (show i < zb from hi))]
    norm_num [Cross,whole]
  rw [D_split,d,d,e zb b lo (.inl rfl),e zb b hi (.inr rfl),
    e za a lo (.inl rfl),e za a hi (.inr rfl)]
  have val : (zb : Axis m).val = m+1 := rfl
  simp only [profile,val,ha _ (.inl rfl),ha _ (.inr rfl),hb,tr_self]
  norm_num [whole,lo,hi]

theorem flags_step (h : Witness F) (n r k : ℕ) :
    alt (ys m) true r (along (ys m) (mesh n (co F (k+1)))) whole =
    alt (ys m) true (r+1) (D (mesh n (co F k))) whole := by
  have eq : flipC (whole (m:=m)) = whole := by funext i; simp [flipC,whole,negSeg]
  rw [alt_boundary ys_nodup,Pi.add_apply]
  have hf := congrFun (alt_flip ys_y true (r+1) (mesh n (co F (k+1)))) whole
  rw [comp_apply,eq] at hf
  rw [← hf,← Pi.add_apply,← alt_add]
  apply on_frame
  intro c hc
  rw [Pi.add_apply,comp_apply,add_comm]
  exact opposed h _ _ hc.good.1 (hc.wall (Nat.succ_ne_zero r))

theorem flags_vanish (h : Witness F) (n k r : ℕ) (hk : k+r = m+1) :
    alt (ys m) true r (along (ys m) (mesh n (co F k))) whole = 0 := by
  induction k generalizing r with
  | zero => rw [alt_large _ _ _ (by rw [ys_len]; omega),Pi.zero_apply]
  | succ k ih =>
    rw [flags_step h n r k]
    have h' : k + (r+1) = m+1 := by omega
    exact (on_frame true (side_step h n k (r+1) (by omega) h')).trans (ih (r+1) h')

/-- A nonvanishing extension with the specified antipodal and radial boundary
conditions is impossible, in every finite dimension. -/
theorem no_witness (h : Witness F) : False := by
  obtain ⟨n,hn⟩ := fine_zero h
  have hv := flags_vanish h n (m+1) 0 rfl
  rw [alt_zero] at hv
  rw [side_top h,hv,add_zero] at hn
  exact one_ne_zero hn

end
end MF31.Cube
