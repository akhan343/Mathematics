module
public import SP03.ConeSlopeLines

/-! Follow a minimizing line to its first intersection with a lower-index
competitor. The slope index strictly decreases at each step, even if the
present parameter is already a multiple intersection. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open HahnSeries
set_option maxHeartbeats 950000

namespace Slopes

variable {δ : Derivation ℚ ℂ ℂ} {P Q : Polynomial F} {r : ℚ} {n : ℕ}

theorem next_wall
    (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (p0 : P.coeff 0 ≠ 0)
    (k : ∀ s, r ≤ s → P.eval (single s 1) ≠ 0)
    (a : Active P r n) (t : 0 < n) :
    ∃ s, r ≤ s ∧ Active P s n ∧ ∃ m, m < n ∧ Active P s m := by
  classical
  let S := (Finset.range n).filter (fun j => P.coeff j ≠ 0)
  let wall (j : ℕ) := ((P.coeff j).order-(P.coeff n).order)/((n:ℚ)-j)
  have one : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t,p0⟩⟩
  obtain ⟨m,b,l⟩ := Finset.exists_min_image S wall one
  obtain ⟨u,v⟩ := Finset.mem_filter.mp b
  have z := Finset.mem_range.mp u
  have pos : 0 < (n:ℚ)-m := sub_pos.mpr (by exact_mod_cast z)
  have rs : r ≤ wall m := by
    apply (le_div_iff₀ pos).mpr
    have e := a.hit.ge.trans (height_le p v r)
    unfold line at e
    linarith
  have eq : line P n (wall m) = line P m (wall m) := by
    have e : wall m * ((n:ℚ)-m) = (P.coeff m).order-(P.coeff n).order :=
      div_mul_cancel₀ _ pos.ne'
    unfold line
    linarith
  have j := minimum_active p (k _ rs) a.nz
  have x : Active P (wall m) n := by
    apply j
    intro i w
    by_cases h : i < n
    · have g : 0 < (n:ℚ)-i := sub_pos.mpr (by exact_mod_cast h)
      have e := (le_div_iff₀ g).mp (l i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,w⟩))
      unfold line
      linarith
    have h' : (n:ℚ) ≤ i := by exact_mod_cast (le_of_not_gt h)
    have e := a.hit.ge.trans (height_le p w r)
    unfold line at e ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr rs)]
  exact ⟨_,rs,x,m,z,v,x.hit.trans eq⟩

theorem interior
    (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (q : ∀ n : ℕ, differentiate 0 δ (Q.coeff n) = (n:F) * Q.coeff n)
    (p0 : P.coeff 0 ≠ 0)
    (k : ∀ s : ℚ, 1 ≤ s → P.eval (single s 1) ≠ 0 ∧ Q.eval (single s 1) ≠ 0)
    (h : ∀ s : ℚ, 1 < s → δ ((P.eval (single s 1) / Q.eval (single s 1)).leadingCoeff)=0)
    (b : 1 < r) :
    height P r - height Q r = (P.coeff 0).order - (Q.coeff 0).order := by
  obtain ⟨n,a⟩ := active_some p (k r b.le).1
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    have w := active_transfer p q (k r b.le).2 (h r b) a
    by_cases t : n=0
    · rw [a.hit,w.hit,t]
      simp [line]
    obtain ⟨s,e,x,m,g,y⟩ := next_wall p p0 (fun s z => (k s (b.le.trans z)).1) a
      (Nat.pos_of_ne_zero t)
    have u := b.trans_le e
    have v := active_transfer p q (k s u.le).2 (h s u) x
    rw [← ih m g u y,a.hit,w.hit,x.hit,v.hit]
    unfold line
    ring

theorem endpoint_bound
    (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (q : ∀ n : ℕ, differentiate 0 δ (Q.coeff n) = (n:F) * Q.coeff n)
    (p1 : P.eval (single 1 1) ≠ 0)
    (k : ∀ r : ℚ, 1 < r → Q.eval (single r 1) ≠ 0)
    {c : ℚ} (d : ∀ r : ℚ, 1 < r → height P r - height Q r = c) :
    c ≤ height P 1 - height Q 1 := by
  obtain ⟨n,a⟩ := active_some p p1
  by_contra! w
  let u := c - (height P 1 - height Q 1)
  have pos : 0 < u := sub_pos.mpr w
  let v := u / ((n:ℚ)+1)
  have ht : 0 < (n:ℚ)+1 := by positivity
  have vp : 0 < v := div_pos pos ht
  have vt : v * ((n:ℚ)+1) = c - (height P 1 - height Q 1) := div_mul_cancel₀ u ht.ne'
  have h : 1 < 1+v := by linarith
  obtain ⟨m,b⟩ := active_some q (k _ h)
  have f := d _ h
  have x := height_le p a.nz (1+v)
  have y := height_le q b.nz 1
  rw [a.hit] at vt
  rw [b.hit] at f
  unfold line at vt x y f
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) vp.le]

end Slopes
end SP03.Series.PoleVariation
end

