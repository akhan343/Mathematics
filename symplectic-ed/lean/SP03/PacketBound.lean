module
public import SP03.PacketPair
public import SP03.PlaneConsequences

/-! Certified lower bounds, including a recursion across every singleton cut. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Packets
open Matrix PrimeLift PrimeFiber Matching

variable {m n l : ℕ}

theorem mobile_tail (h : Tiles n l (fun _ => True)) : Fan.Front 2 n (384*l) := by
  intro d a
  obtain ⟨X,x,g⟩ := Asym.supply
    (a.comp (left 3 n) ((mergeIdx 3 n).injective.comp Sum.inl_injective))
  obtain ⟨Y,y,u⟩ := h _
    (a.comp (Matching.right 3 n) ((mergeIdx 3 n).injective.comp Sum.inr_injective))
  let E := (finProdFinEquiv (m:=384) (n:=l)).symm
  refine ⟨fun i => X (E i).1,fun i => Y (E i).2,?_,fun i => ?_⟩
  · intro i j e
    obtain ⟨c,b⟩ := block_inj.mp e
    exact E.injective (Prod.ext (x c) (y b))
  exact ⟨last a (g _).1 (u _).1 (u _).2.1,(g _).2⟩

def mult (k : ℕ) := if k ≤ 2 then 384 else 64

def seq : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 24
  | n+3 => 4*seq (n+2)+((n+2)*(8*seq (n+1))+(n+2).choose 2*(mult n*seq n))

def surplus (n : ℕ) := (n+2)*(8*seq (n+1))+(n+2).choose 2*(mult n*seq n)

theorem step {n} (s : Supply n (seq n)) (h : Supply (n+1) (seq (n+1))) :
    bridges 1 (n+3) (surplus n) := by
  by_cases k : n≤2
  · interval_cases n
    · exact Asym.three_cross
    · exact Asym.four_cross
    · exact mixed h (mobile_tail two)
  · rw [surplus,mult,ite_eq_right k]
    exact recursive s h

theorem lists (n : ℕ) : Supply n (seq n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact diagonal_points 0
    | 1 => exact diagonal_points 1
    | 2 => exact diagonal_points 2
    | m+3 =>
      rw [seq]
      exact with_one (ih (m+2) (by omega)) (step (ih m (by omega)) (ih (m+1) (by omega)))

theorem gain (n : ℕ) : 4*edDegree (n+2)+surplus n ≤ edDegree (n+3) := by
  have u := step (lists n) (lists (n+1))
  rw [show n+3=1+(n+1+1) by omega] at u ⊢
  exact count_bridges (n:=n+1) u

theorem lower (n : ℕ) : seq n ≤ edDegree n := by
  obtain ⟨d,h,_,_⟩ := independent_on_open (P:=fun _ : Idx n → ℂ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨X,k,g⟩ := lists n d h
  exact regular_lower (diagonal d) X k (fun i => (g i).1)
    (fun i => regular_of_surj (LinearMap.surjective_of_injective (g i).2))

theorem five : 102144 ≤ edDegree 5 := lower 5
theorem six : 1051136 ≤ edDegree 6 := lower 6

open Series Series.Gauge.Plane
theorem central_three : 280 ≤ centreCount 3 3 := by
  have := remaining_three
  have := Asym.rank_three
  omega

theorem central_four : 512 ≤ centreCount 4 3 ∧ 560 ≤ centreCount 4 4 := by
  have t := centre_convolution 3 1 3
  have k := centre_convolution 3 1 4
  norm_num [Series.convolution,Series.counts,Fin.sum_univ_succ,(end_counts 1).1,(end_counts 1).2,three_exact] at t k
  have := central_three
  omega

theorem collision : 7952 ≤ collisionCount 4 := by
  rw [four_collision]
  have := central_four
  omega

theorem rank_three_test :
    GenericCount 3 544 ↔ centreCount 3 3 ≤ 280 := by
  rw [generic_iff_degree,remaining_three]
  have := central_three
  omega

end SP03.Triple.Packets
