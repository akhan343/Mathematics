module
public import SP03.SymAffineThird

/-! Only the products of selected representatives by the eleven fixed
coordinates need reductions. The lists are concrete suffixes of the
degree-five list. The two matrix multipliers use the same 220 top words. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open Series.Gauge.Plane.Pole.Compress MvPolynomial Module
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def four (i : Fin 1854) := low ⟨1569+i.val,by omega⟩

def timesFixed : Option (Fin 11) → S → S
  | none, p => p
  | some i, p => X (Marked.anchor i) * p

def Edges {n : ℕ} (b : Fin n → S) (W : Submodule k S) : Prop :=
  ∀ i j, timesFixed i (b j) ∈ W ⊔ recycled

/-- All remaining checks refer to a fixed, explicitly specified list of
finite polynomial row inclusions. Repeated or already retained products
may be dropped from the check. -/
structure Border : Prop where
  fourth : Edges three (listSpan k four)
  fifth : Edges four (listSpan k low)
  sixth : Edges low (listSpan k low ⊔ listSpan k high)
  xu : Products 0 u First.table
  yu : Products 1 u (SymHidden.padded 220 Data.yu)
  xv : Products 0 v (under Data.xv)
  yv : Products 1 v (under Data.yv)

theorem edge_transfer {n : ℕ} {b : Fin n → S} {B : Submodule k S} {V : Submodule k Alg}
    (e : Edges b B) (h : B ≤ V.comap image) : step g (listSpan k (image ∘ b)) ≤ V := by
  have z : B ⊔ recycled ≤ V.comap image :=
    sup_le h (recycled_zero.trans (by
      intro y hy
      change image y ∈ V
      rw [LinearMap.mem_ker.mp hy]
      exact V.zero_mem))
  refine sup_le (list_le fun i => z (e none i)) (iSup_le fun i => ?_)
  rw [Submodule.map_le_iff_le_comap]
  apply list_le
  intro j
  have t := z (e (some i) j)
  change π (q (X (Marked.anchor i) * b j)) ∈ V at t
  rw [map_mul] at t
  change Residue.P sample two (g i * q (b j)) ∈ V at t
  rw [Residue.P_fixed two _ (fixed i)] at t
  exact t

theorem next {m n : ℕ} {b : Fin n → S} {a : Fin m → S} {d : ℕ}
    (prev : sector (d+2) ≤ listSpan k (image ∘ b)) (e : Edges b (listSpan k a)) :
    sector (d+3) ≤ listSpan k (image ∘ a) := by
  rw [recurrence]
  have inc : step g (sector (d+2)) ≤ step g (listSpan k (image ∘ b)) :=
    sup_le_sup prev (iSup_mono fun _ => Submodule.map_mono prev)
  exact inc.trans (edge_transfer e (lift_list a (in_list k (image ∘ a))))

namespace Border

theorem degree_three : sector 3 ≤ listSpan k (image ∘ three) := third_cover

theorem degree_four (b : Edges three (listSpan k four)) :
    sector 4 ≤ listSpan k (image ∘ four) := next (d:=1) degree_three b

theorem degree_five (b : Edges three (listSpan k four))
    (c : Edges four (listSpan k low)) :
    U₅ ≤ listSpan k (image ∘ low) := next (d:=2) (degree_four b) c

theorem base (r : Border) : finrank k U₅ ≤ 3423 := by
  let : Module.Finite k (listSpan k (image ∘ low)) := list_finite k _
  exact (Submodule.finrank_mono (degree_five r.fourth r.fifth)).trans (list_card k _)

/-- The border checks actually determine the image through degree five
as the span of this explicit list, even if there are dependencies. -/
theorem fifth_equal (r : Border) : U₅ = listSpan k (image ∘ low) :=
  le_antisymm (degree_five r.fourth r.fifth) (list_le (SymAffine.fifth Words.low))

theorem cover (r : Border) : step g U₅ ≤ U₅ ⊔ listSpan k (image ∘ high) := by
  conv => lhs; rw [r.fifth_equal]
  apply edge_transfer r.sixth
  apply sup_le
  · exact lift_list low (fun i => Submodule.mem_sup_left (SymAffine.fifth Words.low i))
  · exact lift_list high (fun i => Submodule.mem_sup_right (in_list k (image ∘ high) i))

def inputs (c : Border) : Inputs Marked.chart := by
  have r : Raw (m:=211) (n:=9) U₅ (g 0) (g 1) (image ∘ high) (image ∘ u) (image ∘ v)
      First.table (SymHidden.padded 220 Data.yu) (under Data.xv) (under Data.yv) :=
    ⟨SymAffine.fifth Words.u,SymAffine.fifth Words.v,product_image c.xu,product_image c.yu,
      product_image c.xv,product_image c.yv⟩
  let e := Data.corrections
  exact close r c.cover 0 1 rfl rfl short e.x e.y e.t e.z

theorem rank (c : Border) : Place.RankAtMost (data sample) 3652 :=
  residue_bound c.base c.inputs

#print axioms base
#print axioms inputs
#print axioms rank
end Border
end SP03.SymAffine
end
