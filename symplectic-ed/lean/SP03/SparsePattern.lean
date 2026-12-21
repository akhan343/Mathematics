module
public import SP03.SparseFinite

/-! Retain the diagonal and one orientation of every pair of vertices outside the allowed graph. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {D Y : ComplexMat m} {S : Set (Entry m)} {d : Idx m → ℂ}


open Pencil
def positions (m : ℕ) : Finset (Entry m) :=
  Finset.univ.filter fun e => e.1=e.2 ∨
    ((halfIdx e.1).val≥3 ∧ (halfIdx e.2).val < (halfIdx e.1).val ∧ (halfIdx e.2).val≠2)

theorem position_iff (i j : Idx m) : (i,j)∈positions m ↔
    i=j ∨ ((halfIdx i).val≥3 ∧ (halfIdx j).val < (halfIdx i).val ∧ (halfIdx j).val≠2) := by
  simp [positions]

theorem diagonal_position (i : Idx m) : (i,i)∈positions m :=
  (position_iff i i).mpr (Or.inl rfl)

theorem sparse_clear (a : AlgebraicIndependent ℚ d) : ClearAt (positions m) (diagonal d) := by
  intro Y c u v h
  by_contra n
  rw [diagonal_transpose] at v
  have b : ∀ i, Y i i=0 := fun i => h _ _ (diagonal_position i)
  have g : Direction d Y := ⟨n,c,u,v,b,zero_mate a u v,two_rows a u v b n⟩
  have w (i j : Fin m) (p : Edge Y i j) :
      ¬(i.val≥3 ∧ j.val < i.val ∧ j.val≠2) := by
    obtain ⟨β,l,rfl,t⟩ := p
    intro y
    apply t
    apply h
    rw [Finset.mem_coe,position_iff]
    right
    cases β <;> exact y
  apply no_network a g
  intro i j p
  have x := w i j p
  have y := w j i (p.back a g)
  have z := p.ne g
  unfold Allowed
  omega

theorem sparse_length (a : Sample (positions m) D) :
    Module.Finite ℂ (PrimeFiber.AlgebraAt D) ∧
    Module.finrank ℂ (PrimeFiber.AlgebraAt D)=edDegree m := by
  obtain ⟨U,t,_⟩ := witnesses m
  have k := t.comp (fun i : Idx m => (i,i)) (fun _ _ h => congrArg Prod.fst h)
  apply coordinate_specialization a (sparse_clear k)
  intro i j q
  exact diagonal_apply_ne _ (fun e => q (e ▸ diagonal_position _))

theorem parameters_three : (positions 3).card=6 := by decide +kernel
theorem parameters_four : (positions 4).card=16 := by decide +kernel

end Pole

end SP03.Series.Gauge.Plane
end

