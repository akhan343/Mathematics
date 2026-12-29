module

public import TR31.WordCubic
public import TR31.SixCheck

/-! Specialization of the packed sparse checker to the six-step induction. -/
@[expose] public section
namespace TR31.Word
open TR31.Small TR31.Split
open TR31.Six (cuts counts)

def tagCol (d : T) (j : ℕ) : Col 3 :=
  ⟨cols d j / 16, cols d j % 16, coord d j, slot d j⟩

def frames (d : T) (n : ℕ) : Frame 3 ℤ :=
  fun (t,j,a,l) => val d n (t*16+j) a l

def ok (d : T) (h n a b m : ℕ) : Prop :=
  (∀ i : Fin m, StrictMono (row d i) ∧ (∀ k, row d i k < n) ∧
    (∀ t : Fin h, ∃ k, InBlock cuts (t.val+1) (row d i k))) ∧
  (∀ j : Fin m, ColOK cuts h n (counts a b) (tagCol d j)) ∧
  (∀ j : Fin m, ∀ u : Fin n, InBlock cuts (tagCol d j).t u →
    ∀ l : Fin 3, val d n (cols d j) u l = 0)

theorem six (d : T) {h n a b m : ℕ} (hm : m < 65536)
    (hs : ok d h n a b m) (ho : ordered d n m)
    (hv : bitTest d.V m (mask 8 m) = true)
    (hq : bitTest d.Q m (mask 24 m) = true) (hw : test d n m = true) :
    W 3 cuts h n (counts a b) m := by
  let r : Fin m → Row 3 := fun i => row d i
  let c : Fin m → Col 3 := fun j => tagCol d j
  have hr (i) : RowOK cuts h n (r i) := by
    refine ⟨(hs.1 i).1,(hs.1 i).2.1,?_⟩
    rintro (_|t) ht hu
    · omega
    · exact (hs.1 i).2.2 ⟨t,by omega⟩
  refine ⟨r,c,hr,hs.2.1,frames d n,?_⟩
  have hh : mat cuts (frames d n) r c = raw d n m := by
    ext i j
    simp only [mat,raw,Matrix.of_apply,entry]
    congr 1
    ext u l
    have hz : (cols d j / 16)*16 + cols d j % 16 = cols d j := by omega
    simp only [r,c,tagCol,frames,Matrix.of_apply,hz]
    by_cases ht : InBlock cuts (cols d j / 16) (row d i u)
    · have ha := hs.2.2 j ⟨row d i u,(hs.1 i).2.1 u⟩ ht l
      change val d n (cols d j) (row d i u) l = 0 at ha
      simp [ht,ha]; rfl
    · simp [ht]; rfl
  rw [hh]
  exact check d hm (fun i => ⟨(hs.1 i).1,(hs.1 i).2.1⟩) ho hv hq hw

end TR31.Word
