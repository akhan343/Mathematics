module
public import SP03.FlowTreeBudget

/-! A path on each checked chart has exactly the exponent used in Merge.exponent. -/
@[expose] public section
noncomputable section
namespace SP03.CaseFlow
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {α ι K : Type*} [Field K]

namespace Packed
open Polynomial Merge
variable (φ : ℤ[X] →+* K) (u : Function.Injective φ)

variable [CharZero K] {Q : Record α} {L R : List α} {D : α → Description}
    {p q : Plane} {s t : State} {e j : Description} {E J : List Description} {r : ℕ}

theorem left_prod (L : List α) (h : ∀ a, Q.pay a=Form.regular (D a).ordinary) :
    (L.map (Q.leftCost φ)).prod =
      edgeProd φ (L.map D) * rectangle (behind φ) (L.flatMap Q.labels) Q.radical := by
  induction L with
  | nil => simp [edgeProd,rectangle]
  | cons a L ih =>
    rw [List.map_cons,List.prod_cons,ih,List.flatMap_cons,Record.leftCost,h]
    simp only [edgeProd,rectangle,List.map_cons,List.prod_cons,List.map_append,List.prod_append]
    ring

theorem right_prod (R : List α) (h : ∀ a, Q.pay a=Form.regular (D a).ordinary) :
    (R.map (Q.rightCost φ)).prod = edgeProd φ (R.reverse.map D) := by
  have a : Q.rightCost φ = (fun x => evalForm φ (Form.regular (D x).ordinary)) := by
    funext x
    rw [Record.rightCost,h]
  simp [edgeProd,List.map_map,Function.comp_def,a]

theorem exponent_pair (r3 : r=3 ∨ r=4) (hp : p ∈ planes r) (hq : q ∈ planes r)
    (l : Route p ⟨p.w,false⟩ (e::E) s) (k : Route q ⟨q.w,false⟩ (j::J) t) :
    ((e::E).length+(j::J).length-1) + basePower p (e::E) s + basePower q (j::J) t =
      Merge.exponent r := by
  have a := (length_formula r3 hp l).1
  have b := (length_formula r3 hq k).1
  simp only [basePower,List.length_cons] at a b ⊢
  rw [show Merge.exponent r = 2*budget r+1 by rfl]
  omega

include u in
theorem pair_cost (r3 : r=3 ∨ r=4) (hp : p ∈ planes r) (hq : q ∈ planes r)
    (l : Route p ⟨p.w,false⟩ (e::E) s) (k : Route q ⟨q.w,false⟩ (j::J) t)
    (a : L.map D=e::E) (b : R.reverse.map D=j::J)
    (h : ∀ x, Q.pay x=Form.regular (D x).ordinary) :
    Q.cost φ none L R * evalForm φ (terminal p s e.height * terminal q t j.height) =
      (φ X)^(Merge.exponent r) * sideWeight φ p (e::E) s e.height *
        sideWeight φ q (j::J) t j.height *
        rectangle (behind φ) (L.flatMap Q.labels) Q.radical := by
  have n : L.length = (e::E).length := by rw [← a,List.length_map]
  have m : R.length = (j::J).length := by rw [← b,List.length_map,List.length_reverse]
  have c : Record.scale φ (none : Option α) (L.length + R.length) =
      (φ X)^((e::E).length+(j::J).length-1) := by rw [n,m]; rfl
  rw [Record.cost,c,left_prod φ L h,right_prod φ R h,a,b,mul,
      ← exponent_pair r3 hp hq l k,pow_add,pow_add]
  have x := route_mass φ u r3 hp l
  have y := route_mass φ u r3 hq k
  generalize rectangle (behind φ) (L.flatMap Q.labels) Q.radical = A
  calc
    _ = (φ X)^((e::E).length+(j::J).length-1) *
        (edgeProd φ (e::E) * evalForm φ (terminal p s e.height)) *
        (edgeProd φ (j::J) * evalForm φ (terminal q t j.height)) * A := by ring
    _ = _ := by rw [x,y]; ring

variable [DecidableEq α] [DecidableEq ι] {f : Arrangement α ι K}
    {S : Finset ι} {rank : α → ℕ} {m d : ι → K}

include u in
/-- The contribution of a fixed pair of nonempty checked routes, including both stops,
the two initial heights, all ordinary weights, all radicals and the actual tensor denominator.
The power is 25 in rank three and 21 in rank four. -/
theorem chart_pair (r3 : r=3 ∨ r=4) (hp : p ∈ planes r) (hq : q ∈ planes r)
    (l : Route p ⟨p.w,false⟩ (e::E) s) (k : Route q ⟨q.w,false⟩ (j::J) t)
    (a : L.map D=e::E) (b : R.reverse.map D=j::J)
    (h : ∀ x, Q.pay x=Form.regular (D x).ordinary)
    (C : Cover φ Q f S L R m d) (g : f.Chains S rank L R)
    (v : Q.Legal) (w : Q.Y.Perm (R.flatMap Q.labels ++ Q.radical))
    (B : List ℤ) (z : ∀ x ∈ B, ∀ y ∈ Q.Y, (x+y).natAbs ≤ 256) :
    ∃ c : ι → ℚ, (∀ i ∈ S, c i=f.c i) ∧ ({f with c} : Arrangement α ι K).Simple ∧
      evalForm φ (Q.complete L R B (terminal p s e.height * terminal q t j.height)) =
        (φ X)^(Merge.exponent r) * sideWeight φ p (e::E) s e.height *
        sideWeight φ q (j::J) t j.height *
        rectangle (behind φ) (L.flatMap Q.labels) Q.radical *
        rectangle (behind φ) B Q.Y *
        ({f with c} : Arrangement α ι K).capacity (Q.z φ) S m d (L++R) := by
  obtain ⟨c,tie,simple,eq⟩ := C.complete_vertices u g v w B
    (terminal p s e.height * terminal q t j.height) z
  refine ⟨c,tie,simple,?_⟩
  rw [eq,← pair_cost φ u r3 hp hq l k a b h]
  ring

theorem rank_powers : Merge.exponent 3=25 ∧ Merge.exponent 4=21 := by decide

#print axioms chart_pair

end Packed

end SP03.CaseFlow
end
