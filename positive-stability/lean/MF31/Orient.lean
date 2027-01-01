module

public import MF31.Local

/-! # The four oriented triangles -/
@[expose] public section

namespace MF31
variable {A : Mat} {i j k l : Ix}

theorem Triangle.abs_rev {a b c p r q U V : ℝ} (t : Triangle a b c p r q U V) :
    |V| ≤ U ∧ 0 < U+V := by
  have u := t.pos
  obtain ⟨ha,hb,hc,hp,hr,hq,_,h,o⟩ := t
  have m : 0 < U+V := lt_trans (by
    have := sub_pos.mpr hp
    have := sub_pos.mpr hr
    have := sub_pos.mpr hq
    positivity) h
  exact ⟨abs_le.mpr ⟨by linarith, o⟩, m⟩

/-- The three winners through a fixed vertex cannot induce a cyclic order
on its three neighbors. -/
theorem Bad.star (h : Bad A) (f : Four i j k l) (u : Win A i j k)
    (v : Win A i k l) (w : Win A i l j) : False := by
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := f
  have p := h.opposite (i := i) (j := j) (k := k) (l := l) (by unfold Four; grind) u w.rot.rot
  have r := h.opposite (i := i) (j := k) (k := l) (l := j) (by unfold Four; grind) v u.rot.rot
  have q := h.opposite (i := i) (j := l) (k := j) (l := k) (by unfold Four; grind) w v.rot.rot
  have s : 0 < cyc A j k l + cyc A j l k := by
    rcases Win.cases A j k l with a|a
    · exact (h.tri j k l jk jl kl a).abs_rev.2
    · rw [add_comm]; exact (h.tri j l k jl jk kl.symm a).abs_rev.2
  have neg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg p r) q) s
  have t1 := h.tri i j k ij ik jk u
  have t2 := h.tri i k l ik il kl v
  have t3 := h.tri i l j il ij jl.symm w
  have eq := mul_le_mul (mul_le_mul t1.abs_rev.1 t2.abs_rev.1 (abs_nonneg _) t1.pos.le)
    t3.abs_rev.1 (abs_nonneg _) (mul_pos t1.pos t2.pos).le
  rw [← abs_mul, ← abs_mul] at eq
  have low := (abs_le.mp eq).1
  unfold edge cyc at neg low
  linarith only [neg,low]

/-- If j beats k and l at vertex i, order the last two vertices so that k beats l. -/
theorem Bad.ordered (h : Bad A) (f : Four i j k l)
    (mx : ∀ m, A m m ≤ A i i) (u : Win A i j k) (v : Win A i j l)
    (w : Win A i k l) : False := by
  have z : Win A j k l := by
    rcases Win.cases A j k l with a|a
    · exact a
    · exact False.elim (h.star (by unfold Four at *; grind) u.rot.rot a.rot.rot w.rot)
  have r := h.opposite (by unfold Four at *; grind) w u.rot.rot
  have t := h.opposite (by unfold Four at *; grind) v.rot z.rot.rot
  rcases le_total (A l l) (A j j) with o|o
  · exact h.same f u v r t (mx k) o
  · rw [edge_comm] at t
    exact h.same (by unfold Four at *; grind) v.rot.rot w.rot.rot t r o (mx k)

theorem Bad.source (h : Bad A) (f : Four i j k l)
    (mx : ∀ m, A m m ≤ A i i) (u : Win A i j k) (v : Win A i j l) : False := by
  rcases Win.cases A i k l with a|a
  · exact h.ordered f mx u v a
  · exact h.ordered (by unfold Four at *; grind) mx v u a

theorem Bad.first (h : Bad A) (f : Four i j k l)
    (mx : ∀ m, A m m ≤ A i i) (u : Win A i j k) : False := by
  rcases Win.cases A i j l with v|v
  · exact h.source f mx u v
  rcases Win.cases A i k l with w|w
  · exact h.star f u w v
  · exact h.source (by unfold Four at *; grind) mx v w

theorem Bad.impossible (h : Bad A) : False := by
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ (fun j => A j j) Finset.univ_nonempty
  have mx : ∀ j, A j j ≤ A i i := fun j => m j (Finset.mem_univ _)
  have perm : ∀ x : Ix, ∃ j k l, Four x j k l := by
    intro x
    fin_cases x
    · exact ⟨1,2,3,by unfold Four; decide⟩
    · exact ⟨0,2,3,by unfold Four; decide⟩
    · exact ⟨0,1,3,by unfold Four; decide⟩
    · exact ⟨0,1,2,by unfold Four; decide⟩
  obtain ⟨j,k,l,f⟩ := perm i
  rcases Win.cases A i j k with u|u
  · exact h.first f mx u
  · exact h.first (l := l) (by unfold Four at *; grind) mx u

end MF31
