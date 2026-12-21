module
public import SP03.FlowTreePair
public import SP03.MergeGuard

/-! Telescoping the actual MergeGuard slack and ordinary weights on a fixed path. -/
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

variable {r : ℕ} {p : Plane} {s t : State} {E : List Description} {e : Description}

def budget (r : ℕ) := r*(8-r)-r*(r-1)/2

/-- A route through the actual checked finite chart. -/
inductive Route (p : Plane) : State → List Description → State → Prop
  | stop (s : State) (hs : s ∈ states p) : Route p s [] s
  | next {e : Description} {E : List Description} {t : State} (s : State) (hs : s ∈ states p) (he : e ∈ directions p s)
      (q : Route p e.dest E t) : Route p s (e::E) t

theorem selected (r3 : r=3 ∨ r=4) (hp : p ∈ planes r) :
    p ∈ planes 3 ++ planes 4 ∧ p.w.length=r := by
  rcases r3 with rfl|rfl
  · have h : (planes 3).all (fun a => a.w.length == 3) = true := by decide +kernel
    exact ⟨List.mem_append_left _ hp,eq_of_beq (List.all_eq_true.mp h _ hp)⟩
  have h : (planes 4).all (fun a => a.w.length == 4) = true := by decide +kernel
  exact ⟨List.mem_append_right _ hp,eq_of_beq (List.all_eq_true.mp h _ hp)⟩

theorem chart (hp : p ∈ planes 3 ++ planes 4) :
    p.common.all ordinaryOK = true ∧
    p.common.length + Merge.slack p ⟨p.w,false⟩ = budget p.w.length ∧
    ∀ s ∈ states p, (ending p s).all ordinaryOK = true ∧
      ∀ e ∈ directions p s, edgeOK p s e=true := by
  have h := charts_ok hp
  simp only [soundChart,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  simp only [List.all_eq_true,budget]
  exact ⟨h.1.1.1,h.1.2,h.2⟩

theorem Route.length (hp : p ∈ planes 3 ++ planes 4) (c : Route p s E t) :
    Merge.slack p s = Merge.slack p t + E.length + (E.flatMap Description.ordinary).length ∧
    (E.flatMap Description.ordinary).all ordinaryOK = true ∧ (ending p t).all ordinaryOK = true := by
  induction c with
  | stop s hs => exact ⟨by simp, rfl, ((chart hp).2.2 s hs).1⟩
  | @next e E t s hs he q ih =>
    have h := ((chart hp).2.2 s hs).2 e he
    simp only [edgeOK,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨l,v,w⟩ := ih
    rw [List.flatMap_cons,List.length_cons,List.length_append,List.all_append]
    exact ⟨by omega,by rw [Bool.and_eq_true]; exact ⟨h.1.1.2,v⟩,w⟩

def extra (p : Plane) (t : State) := p.common ++ ending p t

theorem length_formula (r3 : r=3 ∨ r=4) (hp : p ∈ planes r)
    (c : Route p ⟨p.w,false⟩ E t) :
    freeCount p t + (extra p t).length + (E.flatMap Description.ordinary).length + E.length =
      budget r ∧ (E.flatMap Description.ordinary).all ordinaryOK = true ∧
      (extra p t).all ordinaryOK = true := by
  obtain ⟨a,v⟩ := selected r3 hp
  obtain ⟨l,g,w⟩ := c.length a
  obtain ⟨b,k,_⟩ := chart a
  rw [v] at k
  rw [extra,List.length_append,List.all_append]
  unfold Merge.slack at l k
  exact ⟨by omega,g,by rw [Bool.and_eq_true]; exact ⟨b,w⟩⟩

theorem Route.head (hp : p ∈ planes 3 ++ planes 4) (c : Route p s (e::E) t) :
    e.height.natAbs ≤ 256 ∧ e.height ≠ 0 := by
  cases c with
  | next s hs he q =>
    have h := ((chart hp).2.2 s hs).2 e he
    simp only [edgeOK,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    exact ⟨le_trans h.1.1.1.1 (by decide),h.1.1.1.2⟩

variable [CharZero K]

def unscaled (w : ℤ) := (1+weight φ w) / weight φ w

def ordinary (W : List ℤ) := (W.map (unscaled φ)).prod

include u in
theorem inv_height {w : ℤ} (h : w.natAbs ≤ 256) (a : w ≠ 0) :
    evalForm φ (Form.invSmall w) = φ X * (weight φ w)⁻¹ := by
  have t : φ X ≠ 0 := fun z => X_ne_zero (u (z.trans (map_zero φ).symm))
  rw [small φ h a,weight,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ t,mul_one]

include u in
theorem regular {W : List ℤ} (h : W.all ordinaryOK = true) :
    evalForm φ (Form.regular W) = (φ X)^W.length * ordinary φ W := by
  unfold Form.regular
  rw [fold_prod,one,one_mul]
  induction W with
  | nil => simp [ordinary]
  | cons w W ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := h
    have q : w.natAbs ≤ 256 ∧ w ≠ 0 := of_decide_eq_true a
    have k : evalForm φ (Form.t+Form.invSmall w) = φ X * unscaled φ w := by
      rw [add φ u,param,small φ q.1 q.2,unscaled,weight]
      have t : φ X ≠ 0 := fun z => X_ne_zero (u (z.trans (map_zero φ).symm))
      have d : (w:K) ≠ 0 := Int.cast_ne_zero.mpr q.2
      field_simp
      ring
    rw [List.map_cons,List.prod_cons,k,ih b,List.length_cons,pow_succ]
    simp only [ordinary,List.map_cons,List.prod_cons]
    ring

theorem stop_value (p : Plane) (t : State) :
    evalForm φ (Form.endAt p t) =
      (φ X)^(freeCount p t) * evalForm φ (Form.regular (ending p t)) := by
  have hp (n) : evalForm φ (Form.tpow n)=(φ X)^n := by
    change φ (X^n)/φ 1=_
    simp
  simp only [Form.endAt,freeCount,ending]
  split
  · rw [trim,mul,hp]
  simp [hp,Form.regular]

def terminal (p : Plane) (t : State) (h : ℤ) :=
  Form.regular p.common * Form.endAt p t * Form.invSmall h

def basePower (p : Plane) (E : List Description) (t : State) :=
  freeCount p t + (extra p t).length + (E.flatMap Description.ordinary).length + 1

def sideWeight (p : Plane) (E : List Description) (t : State) (h : ℤ) :=
  ordinary φ (extra p t ++ E.flatMap Description.ordinary) * (weight φ h)⁻¹

def edgeProd (E : List Description) :=
  (E.map (fun e => evalForm φ (Form.regular e.ordinary))).prod

include u in
theorem edge_value (h : (E.flatMap Description.ordinary).all ordinaryOK = true) :
    edgeProd φ E =
      (φ X)^(E.flatMap Description.ordinary).length * ordinary φ (E.flatMap Description.ordinary) := by
  induction E with
  | nil => simp [edgeProd,ordinary]
  | cons e E ih =>
    simp only [List.flatMap_cons,List.all_append,Bool.and_eq_true] at h
    change evalForm φ (Form.regular e.ordinary) * edgeProd φ E = _
    rw [regular φ u h.1,ih h.2,List.flatMap_cons,List.length_append,pow_add]
    simp only [ordinary,List.map_append,List.prod_append]
    ring

include u in
theorem route_mass (r3 : r=3 ∨ r=4) (hp : p ∈ planes r)
    (c : Route p ⟨p.w,false⟩ (e::E) t) :
    edgeProd φ (e::E) * evalForm φ (terminal p t e.height) =
      (φ X)^(basePower p (e::E) t) * sideWeight φ p (e::E) t e.height := by
  obtain ⟨_,w,v⟩ := length_formula r3 hp c
  obtain ⟨k,b⟩ := c.head (selected r3 hp).1
  rw [extra,List.all_append,Bool.and_eq_true] at v
  rw [edge_value φ u w,terminal,mul,mul,stop_value,inv_height φ u k b,
    regular φ u v.1,regular φ u v.2]
  simp only [basePower,sideWeight,extra,ordinary,List.map_append,List.prod_append,
    List.length_append,pow_add,pow_one]
  ring

end Packed

end SP03.CaseFlow
end
