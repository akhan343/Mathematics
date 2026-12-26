module
public import SP03.SymBoundaryEdge
public import SP03.SymBoundaryTailData

/-! The remaining projective checks consist of explicit polynomial
row inclusions. The coefficients on the 75 pairs are prescribed. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Tail
structure Lists where
  n5 : ℕ
  n6 : ℕ
  n7 : ℕ
  a3 : Fin 2641 → Slot 400
  a4 : Fin 8097 → Slot 2641
  a5 : Fin n5 → Slot 8097
  a6 : Fin n6 → Slot n5
  a7 : Fin n7 → Slot n6
  a8 : Fin 2301 → Slot n7
  a9 : Fin 509 → Fin 2301
  a10 : W → Fin 509
  choose : H → Fin 509
  A : Matrix H W F
  B : Matrix H W F

namespace Lists
variable (L : Lists)
abbrev v2 := selected letters links
def v3 := selected v2 L.a3
def v4 := selected L.v3 L.a4
def v5 := selected L.v4 L.a5
def v6 := selected L.v5 L.a6
def v7 := selected L.v6 L.a7
def v8 := selected L.v7 L.a8
def nine (j : Fin 509) : Slot 2301 := (1,L.a9 j)
def v9 := selected L.v8 L.nine
def v10 (j : W) := (X 1 : R) * L.v9 (L.a10 j)

structure Later (p : Bool) : Prop where
  fourth : Edge p 3 v2 L.a3 L.a4
  fifth : Edge p 4 L.v3 L.a4 L.a5
  sixth : Edge p 5 L.v4 L.a5 L.a6
  seventh : Edge p 6 L.v5 L.a6 L.a7
  eighth : Edge p 7 L.v6 L.a7 L.a8
  ninth : Edge p 8 L.v7 L.a8 L.nine
  tenth : ∀ j, j ∉ Set.range L.a10 → j ∉ Set.range L.choose →
    X 1 * L.v9 j ∈ space p 10 L.v10
  pencil : Slices p L.A L.B (L.v9 ∘ L.choose) L.v10

structure Checks (p : Bool) : Prop extends L.Later p where
  third : Edge p 2 letters links L.a3

theorem close {p : Bool} (e : Endgame L.A L.B) (h : L.Checks p) :
    Spans Marked.chart p := by
  have a := grow (second p) h.third
  have b := grow a h.fourth
  have c := grow b h.fifth
  have d := grow c h.sixth
  have f := grow d h.seventh
  have g := grow f h.eighth
  have k := grow g h.ninth
  have z : ∀ i : Letter, (X i : R)^2 ∈ space p 2 v2 := pure (start p)
  have y := advance k (advance g (advance f (advance d (advance c (advance b (advance a z))))))
  refine finish (u:=L.v9) (v:=L.v10) (w:=L.v8) y (fun j => ⟨L.a9 j,rfl⟩) k
    (fun j => ⟨L.a10 j,rfl⟩) ?_ (square e h.pencil)
  intro j
  by_cases r : j ∈ Set.range L.a10
  · obtain ⟨l,rfl⟩ := r
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨l,rfl⟩)
  by_cases r' : j ∈ Set.range L.choose
  · obtain ⟨l,rfl⟩ := r'
    refine Submodule.mem_sup.mpr ⟨act L.A L.v10 l,?_,_,h.pencil.left l,add_sub_cancel _ _⟩
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩))
  exact h.tenth j r r'

#print axioms close
end Lists
end Tail
end SP03.SymBoundary
end
