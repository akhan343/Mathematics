module

public import MF31.Flags

@[expose] public section
namespace MF31.Cube
noncomputable section
open Function
open CharTwo
variable {m : ℕ}

def za : Axis m := ⟨m,by omega⟩
def zb : Axis m := ⟨m+1,by omega⟩
def ys (m : ℕ) := (Finset.Iio (za (m:=m))).toList

theorem ys_y (i : Axis m) (hi : i ∈ ys m) : Y i := by
  simp only [ys,Finset.mem_toList, Finset.mem_Iio] at hi
  exact hi

theorem ys_len : (ys m).length = m := by simp [ys,Fin.card_Iio,za]

theorem ys_nodup : (ys m).Nodup := Finset.nodup_toList _

theorem D_split (f : Co m) (c : Cell m) :
    D f c = d zb f c + (d za f c + along (ys m) f c) := by
  have he : (Finset.univ : Finset (Axis m)) = insert zb (insert za (Finset.Iio za)) := by
    ext i
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_Iio, true_iff,
      Fin.ext_iff,Fin.lt_def,za,zb]
    omega
  rw [D,he,Finset.sum_insert (by simp [za,zb]),
    Finset.sum_insert (by simp)]
  unfold along
  rw [← List.sum_toFinset _ ys_nodup]
  simp [ys]

structure Frame (k : ℕ) (c : Cell m) : Prop where
  good : Good c
  free : ∀ i, Z i → c i = (-1,1)
  count : (active c).card + k = m+2
  wall : k ≠ 0 → Wall Y c

theorem first_frame : Frame 0 (whole (m:=m)) := by
  refine ⟨whole_good,fun _ _ => rfl,?_,by simp⟩
  have e : active (whole (m:=m)) = Finset.univ := by ext; norm_num [whole]
  rw [e]; norm_num [Axis]

variable {c : Cell m} {r k : ℕ}

theorem Frame.next (hc : Frame r c) {i : Axis m} (hy : Y i) (hseg : c i = (-1,1))
    (b : Bool) : Frame (r+1) (tr i (endpt b) c) := by
  have he : Face (endpt b) := by cases b <;> norm_num [Face,endpt]
  refine ⟨hc.good.cut (.inl he) _, ?_,?_,?_⟩
  · intro j hj
    rw [tr_other (show j ≠ i by rintro rfl; exact (not_lt_of_ge hj) hy),hc.free j hj]
  · rw [active_face _ _ he,Finset.card_erase_of_mem (by norm_num [hseg])]
    have := hc.count
    have hm : 0 < (active c).card := Finset.card_pos.mpr ⟨i,by norm_num [hseg]⟩
    omega
  · intro _
    exact ⟨i,hy,by cases b <;> simp [endpt,hseg,lo,hi],by cases b <;> simp [endpt,hseg,lo,hi]⟩

theorem alt_on {l : List (Axis m)} (hl : l.Nodup) (hy : ∀ i ∈ l, Y i) (b : Bool)
    {f g : Co m} (hc : Frame r c) (hu : ∀ i ∈ l, c i = (-1,1))
    (he : ∀ u, Frame (r+k) u → f u = g u) : alt l b k f c = alt l b k g c := by
  induction l generalizing b k r c with
  | nil =>
    cases k with
    | zero => exact he _ hc
    | succ k => simp [alt]
  | cons i l ih =>
    cases k with
    | zero => exact he _ hc
    | succ k =>
      obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
      simp only [List.forall_mem_cons] at hy hu
      have ht (j : Axis m) (hj : j ∈ l) : tr i (endpt b) c j = (-1,1) := by
        rw [tr_other (show j ≠ i by rintro rfl; contradiction),hu.2 j hj]
      simp only [alt]
      rw [ih hl hy.2 _ hc hu.2 he,
        ih hl hy.2 _ (hc.next hy.1 hu.1 b) ht (by rw [show r+1+k=r+(k+1) by omega]; exact he)]

theorem on_frame (b : Bool) {f g : Co m} (he : ∀ u, Frame k u → f u = g u) :
    alt (ys m) b k f whole = alt (ys m) b k g whole :=
  alt_on ys_nodup ys_y b first_frame (fun _ _ => rfl) (by rw [zero_add]; exact he)

theorem Frame.side {j : Axis m} (hj : Z j) {g : Seg → Seg} (hg : Face g)
    (hc : Frame r c) : Good (tr j g c) ∧ Wall Z (tr j g c) ∧
    (active (tr j g c)).card + r = m+1 := by
  have he := hc.free j hj
  refine ⟨hc.good.cut (.inl hg) _,⟨j,hj,?_,?_⟩,?_⟩
  · rcases hg with rfl|rfl <;> simp [he,lo,hi]
  · rcases hg with rfl|rfl <;> simp [he,lo,hi]
  · rw [active_face _ _ hg,Finset.card_erase_of_mem (by norm_num [he])]
    have := hc.count
    have hm : 0 < (active c).card := Finset.card_pos.mpr ⟨j,by norm_num [he]⟩
    omega

end
end MF31.Cube
