module
public import SP03.SymFlag

/-! A short sequence of pure powers suffices at a geometric point. No
basis, zero-dimensionality or reduction of the fiber is assumed. -/
@[expose] public section
noncomputable section
namespace SP03.SymFlag
open SymBoundary SymBoundary.Tail
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
open Series.Gauge.Plane.Pole

/-- The first two coordinates vanish at every point over a field. -/
def Front (p : Bool) : Prop :=
  ∀ {K : Type} [Field K] (v : R →+* K),
    (∀ i, v (Macaulay.generator Marked.chart p i) = 0) → v (X 1) = 0 ∧ v (X 2) = 0

structure Powers (p : Bool) : Prop where
  front : Front p
  third : (X 3 : R)^5 ∈ cut p 5 2
  fourth : (X 4 : R)^5 ∈ cut p 5 2
  rest : ∀ i : Letter, 5 ≤ i.val → i.val ≤ 11 → (X i : R)^4 ∈ cut p 4 4

variable {K : Type} [Field K] {p : Bool} (v : R →+* K)

theorem axes_zero {m : ℕ} (h : ∀ i : Letter, 1 ≤ i.val → i.val ≤ m → v (X i) = 0) :
    axes m ≤ RingHom.ker v := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,l,u,rfl⟩
  exact h i l u

theorem span_zero {s : Set R} (h : ∀ t ∈ s, v t = 0) {x : R}
    (e : x ∈ Submodule.span F s) : v x = 0 := by
  refine Submodule.span_induction (p:=fun y _ => v y = 0) h (map_zero _) ?_ ?_ e
  · intro x y _ _ a b
    rw [map_add,a,b,add_zero]
  · intro a x _ b
    rw [MvPolynomial.smul_eq_C_mul,map_mul,b,mul_zero]

theorem valid_zero (van : ∀ i, v (Macaulay.generator Marked.chart p i) = 0)
    {j : Letter} (nz : v (X j) ≠ 0) {d : ℕ} (hd : d ≤ 12)
    {x : R} (e : x ∈ rel p d) : v x = 0 := by
  have t := e (12-d) (fun _ => j) (by omega)
  have a := span_zero v (s:=Set.range (Macaulay.rows Marked.chart p)) (by
    rintro _ ⟨i,rfl⟩
    rw [Macaulay.rows,map_mul,van,mul_zero]) t
  rw [map_mul] at a
  exact (mul_eq_zero.mp a).resolve_left (by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => nz)

theorem cut_zero (van : ∀ i, v (Macaulay.generator Marked.chart p i) = 0)
    {d m : ℕ} (hd : d ≤ 12)
    (h : ∀ i : Letter, 1 ≤ i.val → i.val ≤ m → v (X i) = 0)
    {j : Letter} (e : (X j : R)^d ∈ cut p d m) : v (X j) = 0 := by
  by_contra nz
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp e
  have z : v b = 0 := axes_zero v h hb
  have t := congrArg v eq
  rw [map_add,valid_zero v van nz hd ha,z,zero_add,map_pow] at t
  exact pow_ne_zero d nz t.symm

theorem initial (van : ∀ i, v (Macaulay.generator Marked.chart p i) = 0)
    (e : Powers p) : ∀ i : Letter, 1 ≤ i.val → i.val ≤ 11 → v (X i) = 0 := by
  obtain ⟨one,two⟩ := e.front v van
  have small (i : Letter) (l : 1 ≤ i.val) (u : i.val ≤ 2) : v (X i) = 0 := by
    rcases (show i = 1 ∨ i = 2 by
        simp only [← Fin.val_inj]; change i.val = 1 ∨ i.val = 2; omega) with rfl|rfl
    · exact one
    exact two
  have four (i : Letter) (l : 1 ≤ i.val) (u : i.val ≤ 4) : v (X i) = 0 := by
    rcases (show i.val ≤ 2 ∨ i = 3 ∨ i = 4 by
        simp only [← Fin.val_inj]; change i.val ≤ 2 ∨ i.val = 3 ∨ i.val = 4; omega) with h|rfl|rfl
    · exact small i l h
    · exact cut_zero v van (by decide) small e.third
    exact cut_zero v van (by decide) small e.fourth
  intro i l u
  rcases le_or_gt i.val 4 with h|h
  · exact four i l h
  exact cut_zero v van (by decide) four (e.rest i h u)

def smallTest (data : Array ℕ) := all 2641 fun j =>
  let i := Cubic.packedWord data j % 32
  decide (1 ≤ i) && decide (i ≤ 11)

theorem small0 : smallTest Test0.words3 = true := by decide +kernel
theorem small1 : smallTest Test1.words3 = true := small0

def heads (L : Lists) : Prop :=
  ∀ j, 1 ≤ (L.a3 j).1.val ∧ (L.a3 j).1.val ≤ 11

theorem heads0 : heads ordinary := fun j => by
  have a := each small0 _ j.isLt
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a
  exact a

theorem heads1 : heads mixed := fun j => by
  have a := each small1 _ j.isLt
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a
  exact a

theorem all_zero {L : Lists} (s : AllSteps p 2 Lists.v2 L.v3) (lo : heads L)
    (van : ∀ i, v (Macaulay.generator Marked.chart p i) = 0) (e : Powers p)
    (i : Letter) : v (X i) = 0 := by
  by_contra nz
  have two : (X i : R)^2 ∈ space p 2 Lists.v2 := pure (start p) i
  have three : (X i : R)^3 ∈ space p 3 L.v3 := by rw [pow_succ']; exact s i _ two
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp three
  have z : v a = 0 := by
    apply span_zero v _ ha
    rintro _ ⟨j,rfl⟩
    change v (X (L.a3 j).1 * Lists.v2 (L.a3 j).2) = 0
    rw [map_mul,initial v van e _ (lo j).1 (lo j).2,zero_mul]
  have t := congrArg v eq
  rw [map_add,z,valid_zero v van nz (by decide) hb,zero_add,map_pow] at t
  exact pow_ne_zero _ nz t.symm

#print axioms all_zero
end SP03.SymFlag
end
