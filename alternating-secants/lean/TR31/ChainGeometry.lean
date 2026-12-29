module
public import TR31.OrbitChain
public import TR31.TransferPure

/-! # Realization of a repeated-cut arithmetic plan -/
@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module Large
open Orbit (Nested)

lemma Good.common_width {k n : ℕ} {x : Three (k+1) n} {v} (h : Good x v) :
    finrank ℂ (tangent (common x)) = cluster (k+2) (n+1-(k+2)) := by
  have h₀ : finrank ℂ (tangent (common x))+1 = 3*((k+2)*(n+1-(k+2))+1) :=
    h.common_step.tan
  unfold cluster
  omega

lemma Good.common_extra {k n : ℕ} {x : Three (k+1) n} {v} (h : Good x v)
    (hn : Nested (k+1) (tangent (common x))) :
    Nested (k+1) (tangent (common (extra x))) := by
  refine Nested.extra (switch _) hn h.extra_step.common_width h.common_step.cof ?_ ?_
  · rw [switch_tangent]
    exact le_sup_left.trans (extra_tangent _)
  · rw [switch_tangent]
    exact le_sup_right.trans (extra_tangent _)

theorem nested_good {k d : ℕ} (hk : 3 ≤ k) (hd : 4 ≤ d) :
    ∃ (x : Three (k+1) (k+1+d)) (v : ⋀[ℂ]^(k+1) (V (k+1+d))),
      Good x v ∧ Nested (k+1) (tangent (common x)) := by
  induction d,hd using Nat.le_induction with
  | base =>
    obtain ⟨x,v,h⟩ := exists_good k 4 hk (by omega)
    refine ⟨x,v,h,Nested.base (by omega) ?_⟩
    rw [h.common_width,show k+1+4+1-(k+1+1)=4 by omega]
  | succ d _ ih =>
    obtain ⟨x,v,h,hn⟩ := ih
    exact ⟨extra x,_,h.extra_step,h.common_extra hn⟩

/-- An honest specialization, with displacement 1 in the transfer. -/
theorem five_chain {k d : ℕ} (hk : 3 ≤ k) (hd : 4 ≤ d) : ChainTriple k (k+1+d+1) := by
  obtain ⟨x,v,h,hn⟩ := nested_good hk hd
  obtain ⟨ha,hb⟩ := cut_shift h.extra_step.shared (t:=1) one_ne_zero
  exact ⟨_,_,_,ha,hb,h.common_extra hn,h.pure_right⟩

#print axioms five_chain
end TR31.Transfer

namespace TR31.Large
open Transfer
variable {p q k n s : ℕ}

theorem secRank_of_chain_triple (hk : 2 ≤ k) (hq : 6 ≤ q) (hn : n=k+q)
    (tr : ChainTriple k n) (plan : ChainPlan (k+2) q s) :
    min (((k+2)+q).choose (k+2)) (s*((k+2)*q+1)) ≤ secRank (k+2) ((k+2)+q) s := by
  obtain ⟨z,X,Y,hX,hY,nested,grp⟩ := tr
  obtain ⟨u,hu⟩ := independent_frame (show k+2 ≤ n+1 by omega)
  obtain ⟨w,hw⟩ := independent_frame (show k+1 ≤ n+1 by omega)
  have hx := Orbit.chain (by omega) plan.lhs (n:=n+1) (by omega) hu hw nested
  have co := costandard hw hu hn (by omega) (by omega)
  have hy := Orbit.co_chain hn hk hq plan.rhs co grp
  apply plan.total.trans
  rw [show k+2+q = n+2 by omega]
  exact Orbit.first u w z hX hY hx hy plan.frames

/-- A repeated-cut plan suffices in degree five and above. -/
theorem secRank_of_chain (hp : 5 ≤ p) (hq : 6 ≤ q) (plan : ChainPlan p q s) :
    min ((p+q).choose p) (s*(p*q+1)) ≤ secRank p (p+q) s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ p by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ q by omega)
  exact secRank_of_chain_triple (by omega) hq (by omega)
    (five_chain (k:=k) (d:=d) (by omega) (by omega)) plan

/-- Degree four uses its own starting triple. -/
theorem secRank_four_of_chain (four : FourNeeds) (hq : 6 ≤ q) (plan : ChainPlan 4 q s) :
    min ((4+q).choose 4) (s*(4*q+1)) ≤ secRank 4 (4+q) s :=
  secRank_of_chain_triple (by omega) hq (by omega) (four hq) plan

#print axioms secRank_of_chain_triple
#print axioms secRank_of_chain
#print axioms secRank_four_of_chain
end TR31.Large
