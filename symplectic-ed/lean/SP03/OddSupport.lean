module
public import SP03.OddFour

/-! A block support with an isolated symplectic pair and a full arbitrary complement. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching
namespace Recursion
variable {n : ℕ}

abbrev Weights (n : ℕ) := Entry 1 ⊕ Entry n → ℂ
abbrev first (n : ℕ) (i : Idx 1) := left 1 n i
abbrev rest (n : ℕ) (i : Idx n) := Matching.right 1 n i
def insert (n : ℕ) : Entry 1 ⊕ Entry n → Entry (1+n) :=
  Sum.elim (fun i => (first n i.1,first n i.2)) (fun i => (rest n i.1,rest n i.2))
abbrev support (n : ℕ) := Set.range (insert n)

theorem insert_inj (n : ℕ) : Function.Injective (insert n) := by
  rintro (x|x) (y|y) e <;>
    simp [insert,first,rest,left,Matching.right] at e
  · exact congrArg Sum.inl (Prod.ext e.1 e.2)
  · exact congrArg Sum.inr (Prod.ext e.1 e.2)

theorem diag (i : Idx (1+n)) : (i,i) ∈ support n := by
  obtain ⟨j,rfl⟩ := (mergeIdx 1 n).surjective i
  rcases j with j|j
  · exact ⟨.inl (j,j),rfl⟩
  · exact ⟨.inr (j,j),rfl⟩

def datum (w : Weights n) := block (matrixOf (w ∘ Sum.inl)) (matrixOf (w ∘ Sum.inr))

theorem sample {w : Weights n} (a : AlgebraicIndependent ℚ w) : Sample (support n) (datum w) := by
  constructor
  · intro i j
    obtain ⟨i,rfl⟩ := (mergeIdx 1 n).surjective i
    obtain ⟨j,rfl⟩ := (mergeIdx 1 n).surjective j
    rw [datum,block_apply]
    rcases i with i|i <;> rcases j with j|j <;> intro h
    · exact (h ⟨.inl (i,j),rfl⟩).elim
    · rfl
    · rfl
    · exact (h ⟨.inr (i,j),rfl⟩).elim
  let e := Equiv.ofInjective (insert n) (insert_inj n)
  have p : (fun i : support n => flat (datum w) i.val)=w ∘ e.symm := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    change flat (datum w) (insert n j)=_
    rcases j with ⟨i,j⟩|⟨i,j⟩ <;>
      simp only [flat,insert,Sum.elim_inl,Sum.elim_inr,datum,first,rest,left,Matching.right,block_apply]
    · rfl
    · rfl
  rw [p]; exact a.comp _ e.symm.injective

def pivot (n : ℕ) : Fin (1+n) := ⟨min 2 n,by omega⟩
def perm (n : ℕ) : Fin (1+n) ≃ Fin (1+n) := Equiv.swap 0 (pivot n)

theorem index (i : Idx 1) : Pencil.halfIdx (both (perm n) (first n i))=pivot n := by
  have a : finSumFinEquiv (.inl (0 : Fin 1) : Fin 1 ⊕ Fin n)=0 := by
    apply Fin.ext; simp
  rcases i with i|i <;> have e : i=0 := Subsingleton.elim _ _ <;>
    simp [e,Pencil.halfIdx,both,first,left,mergeIdx,Equiv.sumSumSumComm,a,perm]

theorem retained (i j : Idx (1+n)) (z : (i,j)∈positions (1+n)) :
    ((both (perm n)).symm i,(both (perm n)).symm j) ∈ support n := by
  rcases (position_iff i j).mp z with e|⟨f,g,k⟩
  · subst j; exact diag _
  have b := (Pencil.halfIdx i).isLt
  have p : (pivot n).val=2 := by simp only [pivot]; omega
  have right (l : Idx (1+n)) (u : (Pencil.halfIdx l).val≠2) :
      ∃ a, (both (perm n)).symm l=rest n a := by
    obtain ⟨a,rfl⟩ := (both (perm n)).surjective l
    rw [Equiv.symm_apply_apply]
    obtain ⟨v,rfl⟩ := (mergeIdx 1 n).surjective a
    rcases v with v|v
    · exact (u (congrArg Fin.val (index v) |>.trans p)).elim
    · exact ⟨v,rfl⟩
  obtain ⟨a,t⟩ := right i (by omega)
  obtain ⟨b',r⟩ := right j k
  rw [t,r]
  exact ⟨.inr (a,b'),rfl⟩

end Recursion

end SP03.Odd
