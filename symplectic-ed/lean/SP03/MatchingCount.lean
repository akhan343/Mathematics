module
public import SP03.MatchingPlace

/-! Counting regular diagonal solutions by the partner of the first coordinate.
Each singleton has four choices and each pair has eight. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

theorem tiles_one : Tiles 1 4 (fun _ => True) := by
  intro d h
  obtain ⟨X,k,g⟩ := singles h
  exact ⟨X,k,fun i => ⟨(g i).1,(g i).2,trivial⟩⟩

theorem tiles_two : Tiles 2 8 (fun M => hit M 0 1) := by
  intro d h
  obtain ⟨X,k,g⟩ := pairs h
  let e : Eight ≃ Fin 8 := Fintype.equivFinOfCardEq (by simp [Eight,Four])
  exact ⟨X ∘ e.symm,k.comp e.symm.injective,fun i => g (e.symm i)⟩

def firstPair (i : Fin (m+1)) : Fin 2 → Fin (m+2) := ![0,i.succ]

theorem firstPair_inj (i : Fin (m+1)) : Function.Injective (firstPair i) := by
  intro j k e
  fin_cases j <;> fin_cases k <;> first | rfl | simp [firstPair] at e
  exact (Fin.succ_ne_zero i e.symm).elim

theorem claim_pair {t : ℕ} (s : Supply m t) {d : Idx (m+2) → ℂ}
    (a : AlgebraicIndependent ℚ d) (i : Fin (m+1)) :
    ∃ Z : Fin (8*t) → ComplexMat (m+2), Function.Injective Z ∧
      ∀ l, Good d (Z l) ∧ ∀ j : Fin (m+1), hit (Z l) 0 j.succ ↔ j=i := by
  obtain ⟨Z,k,h⟩ := position tiles_two s (by omega) (firstPair i) (firstPair_inj i) a
  refine ⟨Z,k,fun l => ⟨(h l).1,fun j => ⟨?_,?_⟩⟩⟩
  · intro w
    obtain ⟨p,q⟩ := (h l).2.1 0 j.succ w
    fin_cases p
    · exact (Fin.succ_ne_zero j q.symm).elim
    · exact Fin.succ_injective _ q.symm
  · rintro rfl
    exact (h l).2.2 0 1 (fun _ e => e)

theorem claim_single {u : ℕ} (s : Supply (m+1) u) {d : Idx (m+2) → ℂ}
    (a : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin (4*u) → ComplexMat (m+2), Function.Injective Z ∧
      ∀ l, Good d (Z l) ∧ ∀ j : Fin (m+1), ¬hit (Z l) 0 j.succ := by
  obtain ⟨Z,k,h⟩ := position tiles_one s (by omega) (fun _ => (0 : Fin (m+2)))
    (fun _ _ _ => Subsingleton.elim _ _) a
  refine ⟨Z,k,fun l => ⟨(h l).1,fun j w => ?_⟩⟩
  obtain ⟨_,e⟩ := (h l).2.1 0 j.succ w
  exact Fin.succ_ne_zero j e.symm

theorem step {t u : ℕ} (s : Supply m t) (q : Supply (m+1) u) :
    Supply (m+2) (4*u+(m+1)*(8*t)) := by
  intro d h
  obtain ⟨X,x,f⟩ := claim_single q h
  choose Y y g using claim_pair s h
  let A (i : Fin (m+1) × Fin (8*t)) := Y i.1 i.2
  have k : Function.Injective A := by
    rintro ⟨i,l⟩ ⟨j,r⟩ e
    change Y i l=Y j r at e
    have t := ((g i l).2 i).mpr rfl
    rw [e] at t
    obtain rfl := ((g j r).2 i).mp t
    exact Prod.ext rfl (y _ e)
  have ne (i j) : X i ≠ A j := by
    intro e
    have n := (f i).2 j.1
    rw [e] at n
    exact n (((g j.1 j.2).2 j.1).mpr rfl)
  let e : Fin (4*u) ⊕ (Fin (m+1) × Fin (8*t)) ≃ Fin (4*u+(m+1)*(8*t)) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨Sum.elim X A ∘ e.symm,(disjoint_sum x k ne).comp e.symm.injective,fun i => ?_⟩
  unfold Function.comp
  rcases e.symm i with i|⟨j,l⟩
  · exact (f i).1
  · exact (g j l).1

def lower : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | m+2 => 4*lower (m+1)+(m+1)*(8*lower m)

theorem diagonal_points (m : ℕ) : Supply m (lower m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro d _
    refine ⟨fun _ => 0,?_,fun _ => ?_⟩
    · change Function.Injective (fun _ : Fin 1 => (0 : ComplexMat 0))
      exact fun _ _ _ => Subsingleton.elim _ _
    · rw [Good,polynomial_system]
      exact ⟨⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩,fun _ _ _ => Subsingleton.elim _ _⟩
  | one =>
    intro d h
    obtain ⟨X,k,g⟩ := singles h
    exact ⟨X,k,fun i => (g i).1⟩
  | more m l r => exact step l r

theorem degree_lower (m : ℕ) : lower m ≤ edDegree m := by
  obtain ⟨d,h,_,_⟩ := independent_on_open (P:=fun _ : Idx m → ℂ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨X,k,g⟩ := diagonal_points m d h
  exact regular_lower (diagonal d) X k (fun i => (g i).1)
    (fun i => regular_of_surj (LinearMap.surjective_of_injective (g i).2))

theorem rank_four : 1216 ≤ edDegree 4 := degree_lower 4
theorem rank_three : 160 ≤ edDegree 3 := degree_lower 3

end SP03.Matching
