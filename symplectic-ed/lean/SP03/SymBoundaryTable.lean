module
public import SP03.SymBoundaryColumns

/-! Combine the rectangular identities with the actual generator rows.
All ordered products, including those involving the trace pivot, are
reduced to the same 400 monomials in the two tests. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def words (cols : Array ℕ) : ListOf 400 F :=
  fun j => mon cols (Fin.natAdd 128 j)

def reduction (s : Array ℕ) (j : Fin 528) (k : Fin 400) : F :=
  if h : j.val < 128 then -rest s ⟨j.val,h⟩ k
  else if j.val - 128 = k.val then 1 else 0

def multTable (idx s : Array ℕ) : Coeff 32 400 F :=
  fun i j => reduction s (if i ≤ j then pos idx i j else pos idx j i)

variable {v t b c cols idx G m s : Array ℕ} {p : Bool}
    (ok : between 0 32 (frameTest v t b c))
    (sh : shape cols idx = true)
    (test : between 0 162 (inputTest v t b c cols G))
    (elim : between 0 128 (reduceTest (forbidden p) G m s))

theorem linear (p : Bool) : Chain Marked.chart p 1 (fun i : Fin 32 => X i) := by
  refine Chain.next (T:=fun i _ j => if i=j then 1 else 0) Chain.start ?_
  intro i _
  simp [ite_smul]

include ok sh test elim

theorem pivot (i : Fin 128) :
    mon cols (Fin.castAdd 400 i) + ∑ j, rest s i j • words cols j ∈ valid Marked.chart p 2 := by
  obtain ⟨zero,left,right⟩ := product (fun r hr =>
    (Bool.and_eq_true_iff.mp (test r (Nat.zero_le _) hr)).1) elim i
  have h : (∑ r, weight m i r • ∑ j, entry G r j • mon cols j) ∈ valid Marked.chart p 2 := by
    apply Submodule.sum_mem
    intro r _
    by_cases z : r.val = forbidden p
    · rw [zero r z,zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (valid_inputs sh ok test p r z)
  simp only [Finset.smul_sum,smul_smul] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_smul] at h
  rw [Fin.sum_univ_add (a:=128) (b:=400)] at h
  simpa only [left,right,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,words] using h

theorem reduce (j : Fin 528) :
    mon cols j - ∑ k, reduction s j k • words cols k ∈ valid Marked.chart p 2 := by
  by_cases h : j.val < 128
  · simpa only [reduction,dite_eq_left h,show Fin.castAdd 400 (⟨j.val,h⟩ : Fin 128) = j from Fin.ext rfl,neg_smul,Finset.sum_neg_distrib,sub_neg_eq_add]
      using pivot ok sh test elim ⟨j.val,h⟩
  · let l : Fin 400 := ⟨j.val-128, by omega⟩
    have e : j = Fin.natAdd 128 l := Fin.ext (show j.val = 128+(j.val-128) by omega)
    have r (k : Fin 400) : reduction s j k = if l=k then 1 else 0 := by
      simp only [reduction,dite_eq_right h,← Fin.val_inj (a:=l) (b:=k)]
      rfl
    simp only [r]
    simp [ite_smul,e,words]

theorem table : Table Marked.chart p 1 (fun i : Fin 32 => X i) (words cols)
    (multTable idx s) := by
  intro i j
  by_cases h : i ≤ j
  · have e := reduce ok sh test elim (pos idx i j)
    rw [mon,pair_pos sh i j h] at e
    simpa only [multTable,ite_eq_left h] using e
  · have e := reduce ok sh test elim (pos idx j i)
    rw [mon,pair_pos sh j i (le_of_not_ge h),mul_comm (X j : R) (X i)] at e
    simpa only [multTable,ite_eq_right h] using e

theorem chain : Chain Marked.chart p 2 (words cols) := Chain.next (linear p) (table ok sh test elim)

#print axioms chain
end SP03.SymBoundary
end
