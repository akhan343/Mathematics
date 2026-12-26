module
public import SP03.SymPowerCheck

/-! Reordering terms by a monomial label. A checked list of addresses
within each label is strictly increasing and labels themselves increase.
Thus equal total sizes suffice to prove every term is visited once. -/
@[expose] public section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    total f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Fin.sum_univ_castSucc]; rfl

namespace Plan
abbrev Inputs (t : Plan) := Σ i : Fin t.n, Fin (t.width i.val)
abbrev Outputs (t : Plan) := Σ k : Fin t.count, Fin (t.size k.val)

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

namespace Verified
variable {t : Plan} (h : Verified t)
include h

theorem checked (k : Fin t.count) :
    (k.val+1 < t.count → t.sig k.val < t.sig (k.val+1)) ∧
    t.size k.val ≤ 10 ∧ all (t.size k.val) (t.term k.val) = true := by
  have v := h.routes _ (Nat.zero_le _) k.isLt
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at v
  exact ⟨fun e => of_decide_eq_true (by simpa only [ite_eq_left e] using v.1.1),v.1.2,v.2⟩

theorem term_ok (k : Fin t.count) (j : Fin (t.size k.val)) :
    let s := t.back k.val j.val
    a s < t.n ∧ b s < t.width (a s) ∧ t.key (a s) (b s) = t.sig k.val ∧
    (j.val+1 < t.size k.val → s < t.back k.val (j.val+1)) := by
  have v := each (h.checked k).2.2 _ j.isLt
  simp only [term,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
  exact ⟨v.1.1.1,v.1.1.2,v.1.2,fun e => of_decide_eq_true
    (by simpa only [ite_eq_left e] using v.2)⟩

def source (h : Verified t) (z : t.Outputs) : t.Inputs :=
  let r := h.term_ok z.1 z.2
  ⟨⟨_,r.1⟩,⟨_,r.2.1⟩⟩

theorem sig_ok (z : t.Outputs) :
    t.key (h.source z).1.val (h.source z).2.val = t.sig z.1.val := (h.term_ok z.1 z.2).2.2.1

theorem inj : Function.Injective h.source := by
  have st : Function.Injective (fun k : Fin t.count => t.sig k.val) :=
    sorted (fun k hk => (h.checked ⟨k,by omega⟩).1 hk)
  intro z z' eq
  have et : z.1 = z'.1 := st (by
    change t.sig z.1.val = t.sig z'.1.val
    rw [← h.sig_ok z,eq,h.sig_ok z'])
  obtain ⟨k,r⟩ := z
  obtain ⟨k',r'⟩ := z'
  change k = k' at et
  subst k'
  have ss : Function.Injective (fun j : Fin (t.size k.val) => t.back k.val j.val) :=
    sorted (fun j hj => (h.term_ok k ⟨j,by omega⟩).2.2.2 hj)
  have i := congrArg (fun z : t.Inputs => z.1.val) eq
  have j := congrArg (fun z : t.Inputs => z.2.val) eq
  change t.back k.val r.val/512 = t.back k.val r'.val/512 at i
  change t.back k.val r.val%512 = t.back k.val r'.val%512 at j
  have er : r = r' := ss (by change t.back k.val r.val = t.back k.val r'.val; omega)
  rw [er]

theorem bij : Function.Bijective h.source := by
  apply (Fintype.bijective_iff_injective_and_card h.source).mpr
  refine ⟨h.inj,?_⟩
  have e := h.same
  rw [SameSize,total_eq,total_eq] at e
  simpa only [Outputs,Inputs,Fintype.card_sigma,Fintype.card_fin] using e.symm

theorem route {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    ∑ i : Fin t.n, ∑ j : Fin (t.width i.val), f i.val j.val =
    ∑ k : Fin t.count, ∑ j : Fin (t.size k.val),
      f (a (t.back k.val j.val)) (b (t.back k.val j.val)) := by
  have e := Equiv.sum_comp (Equiv.ofBijective _ h.bij)
    (fun z : t.Inputs => f z.1.val z.2.val)
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at e
  exact e.symm

theorem grouped {K : Type} [CommSemiring K] (weight : ℕ → K) (f : ℕ → ℕ → K) :
    ∑ i : Fin t.n, ∑ j : Fin (t.width i.val), weight (t.key i.val j.val) * f i.val j.val =
    ∑ k : Fin t.count, weight (t.sig k.val) * ∑ j : Fin (t.size k.val),
      f (a (t.back k.val j.val)) (b (t.back k.val j.val)) := by
  rw [h.route (fun i j => weight (t.key i j) * f i j)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(h.term_ok k j).2.2.1]

#print axioms grouped
end Verified
end Plan
end SP03.SymPower
end
