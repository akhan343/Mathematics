module
public import SP03.SymBoundaryTailCheck
public import SP03.SymBoundaryFrame

/-! From two thin slices of the degree-ten multiplication table to a
quadratic annihilator. No rows of the degree-eleven or twelve tables
need to be supplied. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Tail
abbrev W := Fin 38
abbrev H := Fin 75

def act {n k : ℕ} (A : Matrix (Fin n) (Fin k) F) (v : ListOf k F) : ListOf n F :=
  fun i => ∑ j, A i j • v j

theorem act_one (v : ListOf 38 F) (j : W) : act 1 v j = v j := by
  simp [act,Matrix.one_apply,ite_smul]

theorem act_act {n k l : ℕ} (M : Matrix (Fin n) (Fin k) F)
    (A : Matrix (Fin k) (Fin l) F) (v : ListOf l F) (i : Fin n) :
    act M (act A v) i = act (M*A) v i := by
  simp only [act,Matrix.mul_apply,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem collectRows {n k : ℕ} (M : Matrix (Fin n) (Fin k) F)
    {a b : ListOf k F} {x y : R} {S : Submodule F R}
    (h : ∀ i, x * a i - y * b i ∈ S) (j : Fin n) :
    x * act M a j - y * act M b j ∈ S := by
  have g : ∑ i, M j i • (x * a i - y * b i) ∈ S :=
    S.sum_mem (fun i _ => S.smul_mem _ (h i))
  simpa only [act,Finset.mul_sum,mul_smul_comm,smul_sub,Finset.sum_sub_distrib] using g

variable {p : Bool} {A B : Matrix H W F} {u : ListOf 75 F} {v : ListOf 38 F}

structure Slices (p : Bool) (A B : Matrix H W F) (u : ListOf 75 F) (v : ListOf 38 F) : Prop where
  left : ∀ i, X 1 * u i - act A v i ∈ valid Marked.chart p 10
  right : ∀ i, X 2 * u i - act B v i ∈ valid Marked.chart p 10

theorem square (e : Endgame A B) (h : Slices p A B u v) (j : W) :
    X 1 * (X 1 * v j) ∈ valid Marked.chart p 12 := by
  obtain ⟨⟨M,N,ma,mb,nn⟩⟩ := e
  have comm (i : H) : X 1 * act B v i - X 2 * act A v i ∈ valid Marked.chart p 11 := by
    have r := (valid Marked.chart p 11).sub_mem (Steps.times (h.left i) 2)
      (Steps.times (h.right i) 1)
    rw [mul_sub,mul_sub,mul_left_comm (X 2 : R) (X 1),sub_sub_sub_cancel_left] at r
    exact r
  have rel (i : W) : X 1 * v i - X 2 * act N v i ∈ valid Marked.chart p 11 := by
    have r := collectRows M comm i
    rwa [act_act,act_act,ma,mb,act_one] at r
  have z := collectRows N rel j
  rw [act_act,nn] at z
  have t : act (0 : Matrix W W F) v j = 0 := by simp [act]
  rw [t,mul_zero,sub_zero] at z
  have a := Steps.times (rel j) 1
  rw [mul_sub,mul_left_comm (X 1 : R) (X 2)] at a
  exact ((valid Marked.chart p 12).sub_mem_iff_left (Steps.times z 2)).mp a

#print axioms square
end Tail
end SP03.SymBoundary
end
