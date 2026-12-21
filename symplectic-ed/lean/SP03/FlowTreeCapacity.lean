module
public import SP03.FlowTreeGeneric

/-! The per-vertex capacity factors, including the atom at zero and the continuous density, sum to the weighted order formula. -/
@[expose] public section
noncomputable section
namespace SP03.CaseFlow
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {α ι K : Type*} [Field K]
namespace Arrangement

variable [DecidableEq α] [DecidableEq ι] {f : Arrangement α ι K} {x y : α} {i j : ι}
    {l : List α} {P Q : α → ℚ} {t : Finset ι}

/-- The path rate is the gap minus one after setting the scalar character to minus one. -/
def rate (f : Arrangement α ι K) (z : α → K) (i : ι) := z (f.b i)-z (f.a i)-1

/-- The two order factors include arbitrary atom masses and continuous densities.
The prescribed chain walls have order factors one and zero. -/
def charged (f : Arrangement α ι K) (z : α → K) (S : Finset ι) (m b : ι → K) :=
  { f with
    lo := fun i => if i ∈ S then 1 else m i-b i
    hi := fun i => if i ∈ S then 0 else m i+b i/f.rate z i }

/-- A chain contributes an inverse gap when tied, and vanishes on an order violation.
An enabled non-chain edge contributes the saturated, unused or free factor
according to the sign of its affine slack. -/
def localFactor (f : Arrangement α ι K) (z : α → K) (S : Finset ι) (m b : ι → K)
    (P : α → ℚ) (i : ι) : K :=
  if i ∈ S then
    if f.slack P i = 0 then (z (f.b i)-z (f.a i))⁻¹
    else if f.slack P i < 0 then 1 else 0
  else
    if f.slack P i = 0 then -b i / f.rate z i
    else if f.slack P i < 0 then m i-b i else m i+b i/f.rate z i

/-- Direct weighted sum over the actual intersections of all the affine walls. -/
def capacity (f : Arrangement α ι K) (z : α → K) (S : Finset ι) (m b : ι → K) (l : List α) :=
  ∑ t ∈ f.vertices l, ∏ i ∈ f.edges, f.localFactor z S m b (f.point t) i

theorem local_eq (z : α → K) (u : Function.Injective z) (v : f.Valid l)
    (S : Finset ι) (m b : ι → K) (P : α → ℚ) (e : i ∈ f.edges)
    (r : i ∉ S → f.rate z i ≠ 0) :
    f.localFactor z S m b P i = (f.charged z S m b).factor z P i := by
  have n : z (f.b i) - z (f.a i) ≠ 0 :=
    sub_ne_zero.mpr (u.ne (v i e).2.2.symm)
  have h : f.rate z i + 1 = z (f.b i) - z (f.a i) := sub_add_cancel _ _
  by_cases k : i ∈ S
  · simp [localFactor,factor,charged,slack,k,one_div]
  have t := CaseFlow.free (m i) (b i) _ (r k) (h.trans_ne n)
  rw [h,arc] at t
  have q : (f.charged z S m b).slack P i = f.slack P i := rfl
  rw [factor,q,localFactor,ite_eq_right k]
  simp only [charged,ite_eq_right k]
  split
  · exact t.symm
  rfl

theorem capacity_words (z : α → K) (u : Function.Injective z) (v : f.Valid l)
    (n : l.Nodup) (s : f.Simple) (S : Finset ι) (m b : ι → K)
    (r : ∀ i ∈ f.edges, i ∉ S → f.rate z i ≠ 0) :
    f.capacity z S m b l = words z l (f.charged z S m b).walls := by
  rw [← value_words z u (v := show (f.charged z S m b).Valid l from v) n s]
  refine sum_congr rfl ?_
  intro t _
  exact prod_congr rfl (fun i p => local_eq z u v S m b (f.point t) p (r i p))

/-- The affine cost construction in Section 22 needs no given generic offsets.
A choice preserving any prescribed chain costs exists, and its vertex sum equals
the order sum. The weights at infinity use the original arrangement. -/
theorem capacity_formula (z : α → K) (u : Function.Injective z) (v : f.Valid l)
    (n : l.Nodup) (S : Finset ι) (w : S ⊆ f.edges) (rank : α → ℕ)
    (g : Set.InjOn f.b S) (p : ∀ i ∈ S, rank (f.a i) < rank (f.b i))
    (m b : ι → K) (r : ∀ i ∈ f.edges, i ∉ S → f.rate z i ≠ 0) :
    ∃ c : ι → ℚ, (∀ i ∈ S, c i = f.c i) ∧ ({f with c} : Arrangement α ι K).Simple ∧
      ({f with c} : Arrangement α ι K).capacity z S m b l = words z l (f.charged z S m b).walls ∧
      ({f with c} : Arrangement α ι K).capacity z S m b l = contract z l (f.charged z S m b).walls := by
  obtain ⟨c,h,s⟩ := simple_costs f S w rank g p
  have a := capacity_words z u (f:={f with c}) v n s S m b r
  exact ⟨c,h,s,a,a.trans (contract_eq z l (f.charged z S m b).walls n u).symm⟩

end Arrangement

end SP03.CaseFlow
end
