module

public import TR31.CubeAnchorFirst
public import TR31.JacobianRank

/-!
# Removing tagged frames from mixed witnesses

The selected columns of a nonzero integral minor are independent over ℚ.
Any subfamily supplies an integral minor of the corresponding order.
A removed tagged frame can remove at most the width of its block times
the number of its allowed replacement slots.
-/

@[expose] public section
namespace TR31.CubeAnchor
open Matrix
open Split (InBlock Row RowOK)

variable {n h u v : ℕ} {e : ℕ → ℕ} {a b : Counts}

lemma restrict_minor (r : Fin u → Row 3) (c : Fin u → Col)
    (hr : ∀ i, RowOK e h n (r i))
    (x : Frame ℤ) (hx : (mat e x r c).det ≠ 0) (j : Fin v → Fin u)
    (hj : Function.Injective j) (hc : ∀ i, ColOK e h n b (c (j i))) :
    W e h n b v := by
  let M := mat e (Int.castRingHom ℚ ∘ x) r c
  have hM : M.det ≠ 0 := by
    unfold M
    rw [← map_minor]
    simpa using hx
  let B := M.submatrix id j
  have hli : LinearIndependent ℚ B.transpose.row :=
    (linearIndependent_cols_of_det_ne_zero hM).comp j hj
  have hB : B.rank = v := by
    rw [← rank_transpose,hli.rank_matrix,Fintype.card_fin]
  obtain ⟨α,β,hdet⟩ := exists_minor_of_rank B
  rw [← hB]
  refine ⟨r ∘ α,c ∘ j ∘ β,fun i => hr _,fun i => hc _,x,fun hz => hdet ?_⟩
  change (mat e (Int.castRingHom ℚ ∘ x) (r ∘ α) (c ∘ j ∘ β)).det = 0
  rw [← map_minor,hz,map_zero]

/-- A witness of order u yields one of any smaller order. -/
theorem W.down (hw : W e h n a u) (hv : v ≤ u) : W e h n a v := by
  obtain ⟨r,c,hr,hc,x,hx⟩ := hw
  exact restrict_minor r c hr x hx _ (Fin.castLE_injective hv) (fun i => hc _)

/-- Full, partial and carrier tagged frames allow three, one and two slots. -/
def slots (q : Fin 4) : ℕ := if q = 0 then 3 else if q = 1 then 1 else 2

def slotIndex (q : Fin 4) (l : Fin 3) : ℕ := if q = 1 then 0 else l.val

lemma slotIndex_lt {c : Col} (hc : ColOK e h n a c) (ht : 0 < c.t) :
    slotIndex c.q c.l < slots c.q := by
  by_cases h0 : c.q = 0
  · simp [slotIndex,slots,h0]
  by_cases h1 : c.q = 1
  · simp [slotIndex,slots,h1]
  have h2 : 2 ≤ c.q.val := by omega
  have hne : c.l ≠ 2 := fun heq => (Nat.ne_zero_of_lt ht) (hc.2.2.2.2.2 h2 |>.2.2 heq).1
  simp only [slotIndex,slots,ite_eq_right h0,ite_eq_right h1]
  omega

lemma eq_of_key {c d : Col} (hc : ColOK e h n a c) (hd : ColOK e h n a d)
    (ht : c.t = d.t) (hq : c.q = d.q) (hj : c.j = d.j) (hi : c.i = d.i)
    (hl : slotIndex c.q c.l = slotIndex d.q d.l) : c = d := by
  have heq : c.l = d.l := by
    by_cases h1 : d.q = 1
    · exact (hc.2.2.2.2.1 (hq.trans h1)).trans (hd.2.2.2.2.1 h1).symm
    · exact Fin.ext (by simpa [slotIndex,hq,h1] using hl)
  cases c
  cases d
  simp_all

/-- A decrease by at most δ in a single positive tag and kind costs at most
w times the number of allowed slots per deleted frame, where w bounds the
block width. Counts elsewhere can increase. -/
theorem W.delete (hw : W e h n a u) (t : ℕ) (q : Fin 4) (w δ : ℕ)
    (ht : 0 < t) (he : e t ≤ e (t-1) + w)
    (hcounts : ∀ i, i ≤ h → ∀ r, a i r ≤ b i r + if i = t ∧ r = q then δ else 0) :
    W e h n b (u - w * slots q * δ) := by
  classical
  obtain ⟨r,c,hr,hc,x,hx⟩ := hw
  have cinj : Function.Injective c := by
    intro i j h
    by_contra hne
    exact hx (det_zero_of_column_eq hne (fun l => by simp [mat,h]))
  let bad (i : Fin u) := b (c i).t (c i).q ≤ (c i).j
  have data (i : {i // bad i}) :
      (c i).t = t ∧ (c i).q = q ∧ b t q ≤ (c i).j ∧ (c i).j < b t q + δ ∧
      e (t-1) ≤ (c i).i ∧ (c i).i < e (t-1) + w := by
    have hj := i.property
    unfold bad at hj
    have hlt := (hc i).2.1
    have h := hcounts (c i).t (hc i).1 (c i).q
    split at h
    · next hpair =>
        obtain ⟨hti,hqi⟩ := hpair
        have hblock := (hc i).2.2.2.1 (by omega)
        rw [hti,hqi] at hj hlt h
        rw [hti] at hblock
        exact ⟨hti,hqi,hj,by omega,hblock.1,lt_of_lt_of_le hblock.2 he⟩
    · omega
  let key : {i // bad i} → Fin w × Fin (slots q) × Fin δ := fun i =>
    (⟨(c i).i - e (t-1), by have := data i; omega⟩,
     ⟨slotIndex (c i).q (c i).l, by
       rw [← (data i).2.1]
       exact slotIndex_lt (hc i) (by rw [(data i).1]; exact ht)⟩,
     ⟨(c i).j - b t q, by have := data i; omega⟩)
  have kinj : Function.Injective key := by
    intro i j hij
    apply Subtype.ext
    apply cinj
    obtain ⟨hit,hiq,hijlo,_,hiilo,_⟩ := data i
    obtain ⟨hjt,hjq,hjjlo,_,hjilo,_⟩ := data j
    have hrow : (c i).i - e (t-1) = (c j).i - e (t-1) :=
      congrArg (fun y => y.1.val) hij
    have hslot : slotIndex (c i).q (c i).l = slotIndex (c j).q (c j).l :=
      congrArg (fun y => y.2.1.val) hij
    have hframe : (c i).j - b t q = (c j).j - b t q :=
      congrArg (fun y => y.2.2.val) hij
    exact eq_of_key (hc i) (hc j) (hit.trans hjt.symm) (hiq.trans hjq.symm)
      (by omega) (by omega) hslot
  have hbad : Fintype.card {i // bad i} ≤ w * slots q * δ := by
    simpa [mul_assoc] using Fintype.card_le_of_injective key kinj
  have hgood : Fintype.card (Fin (u - w * slots q * δ)) ≤ Fintype.card {i // ¬bad i} := by
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_fin]
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hgood
  refine restrict_minor r c hr x hx (Subtype.val ∘ j)
    (Subtype.val_injective.comp j.injective) ?_
  intro i
  exact ⟨(hc (j i)).1, lt_of_not_ge (j i).property, (hc (j i)).2.2⟩

end TR31.CubeAnchor
