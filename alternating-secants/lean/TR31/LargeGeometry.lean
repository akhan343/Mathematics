module
public import TR31.OrbitFirst
public import TR31.TransferStandard
public import TR31.TransferPure

/-!
# Geometric realization of a feasible large-format plan

The first cut transfers one column per triple. For its right child
we use the opposite elementary cuts of face spaces. None of these
steps assumes a rank computation in growing ambient dimension.
-/
@[expose] public section
noncomputable section
namespace TR31.Large
open Transfer
open Orbit (move Pure)

theorem secRank_of_triple {k d s : ℕ} (hk : 3 ≤ k) (hd : 4 ≤ d)
    (plan : First (k+2) (d+2) s)
    {x : Three (k+1) (k+1+d)} {v : ⋀[ℂ]^(k+1) (V (k+1+d))}
    (good : Transfer.Good x v)
    (hL : ∃ g, Pure (move g (tangent (common (extra x))))
      (3*((k+2)*d+1)-1) (3*(k+2)))
    (hR : ∃ g, Pure (move g (augmented (common (extra x))
      (inside (k+1) (k+1+d+1) (inside (k+1) (k+1+d) v)))) (3*(k+2)+1) 0) :
    min (((k+2)+(d+2)).choose (k+2)) (s*((k+2)*(d+2)+1)) ≤
      secRank (k+2) ((k+2)+(d+2)) s := by
  let n := k+1+d
  obtain ⟨u,hu⟩ := independent_frame (show k+2 ≤ n+2 by unfold n; omega)
  obtain ⟨w,hw⟩ := independent_frame (show k+1 ≤ n+2 by unfold n; omega)
  have hl : n+1 = k+1+(d+2-1) := by unfold n; omega
  have hr : n+1 = k+(d+2) := by unfold n; omega
  have st := standard hu hw hl (by omega) (by omega)
  have co := costandard hw hu hr (by omega) (by omega)
  have hx := Orbit.second hl (by omega) (by omega) plan.lhs st hL
  have hy := Orbit.co_second hr (by omega) (by omega) plan.rhs co hR
  obtain ⟨ha,hb⟩ := cut_shift good.extra_step.shared (t:=1) one_ne_zero
  apply plan.total.trans
  rw [show (k+2)+(d+2) = n+3 by unfold n; omega]
  exact Orbit.first u w (shift (extra x) 1) ha hb hx hy plan.frames

#print axioms secRank_of_triple

/-- The finite integer plan suffices, unconditionally, in every indicated format. -/
theorem secRank_of_first_five {p q s : ℕ} (hp : 5 ≤ p) (hq : 6 ≤ q) (plan : First p q s) :
    min ((p+q).choose p) (s*(p*q+1)) ≤ secRank p (p+q) s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ p by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ q by omega)
  obtain ⟨x,v,good⟩ := exists_good k d (by omega) (by omega)
  exact secRank_of_triple (by omega) (by omega) plan good good.pure_left good.pure_right

theorem secRank_of_first {p q s : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) (plan : First p q s) :
    min ((p+q).choose p) (s*(p*q+1)) ≤ secRank p (p+q) s :=
  secRank_of_first_five (by omega) hq plan

#print axioms secRank_of_first_five
#print axioms secRank_of_first
end TR31.Large
