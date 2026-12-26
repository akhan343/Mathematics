module
public import SP03.SymFourthLayout

/-! The ordered list of factorizations visits every quadratic product
exactly once. Strict increase of the monomial signatures separates rows,
and strict increase of source addresses separates entries within a row.
Running offsets certify that no source has been omitted. -/
@[expose] public section
noncomputable section
namespace SP03.SymFourth
open SymHidden Layout
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private theorem count_slots {n v : ℕ} {baseOffset width : ℕ → ℕ}
    (p : 0 < n) (h : ∀ i < n, offsetTest n v baseOffset width i = true) :
    Fintype.card (Σ i : Fin n, Fin (width i.val)) = v := by
  have step (i : ℕ) (hi : i < n) := Bool.and_eq_true_iff.mp (h i hi)
  have total (m : ℕ) (le : m ≤ n) :
      ∑ i : Fin m, width i.val = if m < n then baseOffset m else v := by
    induction m with
    | zero =>
      have z := (step 0 p).1
      simp only [ite_true,beq_iff_eq] at z
      simp [z,p]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin m, width i.val) + width m = _
      rw [ih (by omega),ite_eq_left (by omega)]
      exact beq_iff_eq.mp (step m le).2
  simp only [Fintype.card_sigma,Fintype.card_fin,total n le_rfl,lt_self_iff_false,ite_false]

private theorem sorted {n : ℕ} {f : ℕ → ℕ}
    (hs : ∀ i : ℕ, i+1 < n → f i < f (i+1)) :
    Function.Injective (fun i : Fin n => f i.val) := by
  have lt (i j : ℕ) (hj : j < n) (e : i < j) : f i < f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i = j
      · subst i; exact hs _ hj
      exact (ih (by omega) (by omega)).trans (hs _ hj)
  intro i j eq
  exact Fin.ext (le_antisymm (le_of_not_gt (fun h => (lt _ _ i.isLt h).ne eq.symm))
    (le_of_not_gt (fun h => (lt _ _ j.isLt h).ne eq)))

namespace Layout
abbrev Sources (a : Layout) := Σ i : Fin a.n, Fin (a.size i.val)
abbrev Outputs (a : Layout) := Σ t : Fin a.count, Fin (a.ways t.val)
end Layout

namespace Routed
variable {a : Layout} (h : Routed a)
include h

theorem basic_ok : a.degree+2 ≤ 7 ∧ a.lanes ≤ 96 := by
  have e := (Bool.and_eq_true_iff.mp h.basic).1
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using e

theorem goal_ok (j : Fin a.lanes) :
    row a.goal j.val < a.count ∧ a.lane (row a.goal j.val) = j.val ∧
    a.sig (row a.goal j.val) = (a.degree+2) * single (a.start+j.val) := by
  have e := each (Bool.and_eq_true_iff.mp h.basic).2 _ j.isLt
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

theorem source_ok (i : Fin a.n) :
    a.mono i.val = sigWord a.degree (a.word i.val) :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (h.src _ (Nat.zero_le _) i.isLt)).2

theorem slotCount : Fintype.card a.Outputs = Fintype.card a.Sources := by
  apply Eq.trans (b:=a.volume)
  · apply count_slots (baseOffset:=a.prior) h.pos.2
    intro t ht
    have v := h.out _ (Nat.zero_le _) ht
    simp only [routeTest,Bool.and_eq_true] at v
    exact v.1.1.1.1
  symm
  apply count_slots (baseOffset:=a.off) h.pos.1
  exact fun i hi => (Bool.and_eq_true_iff.mp (h.src i (Nat.zero_le _) hi)).1

theorem row_ok (t : Fin a.count) :
    (t.val+1 < a.count → a.sig t.val < a.sig (t.val+1)) ∧
    (a.lane t.val < a.lanes → row a.goal (a.lane t.val) = t.val) ∧
    a.ways t.val ≤ 10 ∧ all (a.ways t.val) (a.termTest t.val) = true := by
  have v := h.out _ (Nat.zero_le _) t.isLt
  simp only [routeTest,Bool.and_eq_true,decide_eq_true_eq] at v
  refine ⟨fun hn => of_decide_eq_true ?_,fun hn => beq_iff_eq.mp ?_,v.1.2,v.2⟩
  · simpa only [ite_eq_left hn] using v.1.1.1.2
  · simpa only [ite_eq_left hn] using v.1.1.2

theorem slot_ok (t : Fin a.count) (r : Fin (a.ways t.val)) :
    let s := a.back t.val r.val
    index s < a.n ∧ grd s = a.group (index s) ∧ col s < a.width (grd s) ∧
    a.mono (index s) + get a.pairSigs (grd s) (col s) = a.sig t.val ∧
    (r.val+1 < a.ways t.val → s < a.back t.val (r.val+1)) := by
  have v := each (h.row_ok t).2.2.2 _ r.isLt
  simp only [termTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
  exact ⟨v.1.1.1.1,v.1.1.1.2,v.1.1.2,v.1.2,fun hr =>
    of_decide_eq_true (by simpa only [ite_eq_left hr] using v.2)⟩

def source (h : Routed a) (z : a.Outputs) : a.Sources :=
  let s := a.back z.1.val z.2.val
  let e := h.slot_ok z.1 z.2
  ⟨⟨index s,e.1⟩,⟨col s,show col s < a.width (a.group (index s)) from e.2.1 ▸ e.2.2.1⟩⟩

theorem sig_ok (z : a.Outputs) :
    a.mono (h.source z).1.val +
      get a.pairSigs (a.group (h.source z).1.val) (h.source z).2.val = a.sig z.1.val := by
  have v := h.slot_ok z.1 z.2
  simp only [source,← v.2.1]
  exact v.2.2.2.1

theorem source_injective : Function.Injective h.source := by
  have st : Function.Injective (fun t : Fin a.count => a.sig t.val) :=
    sorted (fun t ht => (h.row_ok ⟨t,by omega⟩).1 ht)
  intro z z' eq
  have et : z.1 = z'.1 := st (by
    change a.sig z.1.val = a.sig z'.1.val
    rw [← h.sig_ok z,eq,h.sig_ok z'])
  obtain ⟨t,r⟩ := z
  obtain ⟨t',r'⟩ := z'
  change t = t' at et
  subst t'
  have ss : Function.Injective (fun r : Fin (a.ways t.val) => a.back t.val r.val) :=
    sorted (fun r hr => (h.slot_ok t ⟨r,by omega⟩).2.2.2.2 hr)
  have i := congrArg (fun z : a.Sources => z.1.val) eq
  have k := congrArg (fun z : a.Sources => z.2.val) eq
  change index (a.back t.val r.val) = index (a.back t.val r'.val) at i
  change col (a.back t.val r.val) = col (a.back t.val r'.val) at k
  have g := (h.slot_ok t r).2.1.trans
    ((congrArg a.group i).trans (h.slot_ok t r').2.1.symm)
  have er : r = r' := ss (by
    change a.back t.val r.val = a.back t.val r'.val
    unfold index at i
    unfold col at k
    unfold grd at g
    omega)
  rw [er]

theorem sum_route {M : Type} [AddCommMonoid M] (f : a.Sources → M) :
    ∑ z : a.Outputs, f (h.source z) = ∑ i : a.Sources, f i := by
  have bij := (Fintype.bijective_iff_injective_and_card h.source).mpr
    ⟨h.source_injective,h.slotCount⟩
  exact Equiv.sum_comp (Equiv.ofBijective _ bij) f

#print axioms sum_route
end Routed
end SP03.SymFourth
end
