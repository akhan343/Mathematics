module

public import MF31.Orient
public import MF31.Spectral

/-! # The positive stability conjecture in order four -/
@[expose] public section

namespace MF31
open Matrix

private theorem det_pos {A : Mat} (h : IsP A) {n : ℕ} [NeZero n]
    (e : Fin n ↪ Ix) : 0 < (A.submatrix e e).det := by
  have hp := h _ (Finset.univ_nonempty.map (f := e))
  rw [← Matrix.principalMinor_submatrix, Matrix.principalMinor_def] at hp
  let g : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
    ⟨Subtype.val, fun i => ⟨i,Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Matrix.det_submatrix_equiv_self g (A.submatrix e e)]
  exact hp

private theorem singles {A : Mat} (h : IsP A) (i : Ix) : 0 < A i i := by
  let e : Fin 1 ↪ Ix := ⟨fun _ => i, Function.injective_of_subsingleton _⟩
  have h1 := det_pos h e
  rw [Matrix.det_fin_one] at h1
  exact h1

private theorem pairs {A : Mat} (h : IsP A) (i j : Ix) (ij : i ≠ j) :
    edge A i j < A i i * A j j := by
  let e : Fin 2 ↪ Ix := ⟨![i,j], by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [Ne.symm ij]⟩
  have z := det_pos h e
  rw [Matrix.det_fin_two] at z
  exact sub_pos.mp z

private theorem trace_perm (B : Matrix (Fin 3) (Fin 3) ℝ) (e : Equiv.Perm (Fin 3)) :
    (B.submatrix e e).trace = B.trace := Equiv.sum_comp e (fun i => B i i)

private theorem triple {A : Mat} (h : IsP2 A) (hs : ¬ Stable A)
    (i j k : Ix) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    let B := A.submatrix ![i,j,k] ![i,j,k]
    B.trace * B.adjugate.trace < B.det := by
  have cover : ∀ x y z : Ix, ∃ t : Ix, x ≠ t ∧ y ≠ t ∧ z ≠ t := by decide
  obtain ⟨l,il,jl,kl⟩ := cover i j k
  obtain ⟨x,hx⟩ := Fin.exists_succAbove_eq il
  obtain ⟨y,hy⟩ := Fin.exists_succAbove_eq jl
  obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq kl
  have hin : Function.Injective (![x,y,z] : Fin 3 → Fin 3) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp at huv ⊢ <;> grind
  let e : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hin)
  have he : ![i,j,k] = l.succAbove ∘ e := by
    funext m
    fin_cases m
    · exact hx.symm
    · exact hy.symm
    · exact hz.symm
  dsimp only
  rw [he, ← Matrix.submatrix_submatrix, adjugate_submatrix_equiv_self, trace_perm,
    trace_perm, Matrix.det_submatrix_equiv_self]
  exact deletion_bad A h hs l

/-- Hershkowitz and Keller, Question 6.2, in dimension four. -/
theorem stability_four (A : Matrix (Fin 4) (Fin 4) ℝ) (h : IsP2 A) : Stable A := by
  by_contra hs
  refine Bad.impossible (A := A) ⟨singles h.1, pairs h.1, singles h.2, pairs h.2, ?_⟩
  intro i j k ij ik jk win
  refine ⟨singles h.1 i, singles h.1 j, singles h.1 k, pairs h.1 i j ij,
    pairs h.1 i k ik, pairs h.1 j k jk, ?_, ?_, win⟩
  · unfold edge cyc; ring
  · have hh := triple h hs i j k ij ik jk
    dsimp only at hh
    rw [Matrix.adjugate_fin_three, Matrix.det_fin_three] at hh
    have tr3 (B : Matrix (Fin 3) (Fin 3) ℝ) : B.trace = B 0 0 + B 1 1 + B 2 2 := by
      simp [Matrix.trace, Fin.sum_univ_succ, add_assoc]
    rw [tr3, tr3] at hh
    simp at hh
    unfold edge cyc
    linarith only [hh]

end MF31
