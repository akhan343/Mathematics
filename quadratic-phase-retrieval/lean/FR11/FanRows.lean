module
public import FR11.FanRank

/-!
# Combinations of low rank and common kernels
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Module Matrix
variable {d m r t : ℕ}

/-- Any surjective linear recombination of the outputs. -/
def combine (A : Family ℝ d m) (T : Vec m →ₗ[ℝ] Vec t) : Family ℝ d t :=
  matrices (fun x y => T (outputs A x y))

theorem combine_apply (A : Family ℝ d m) (hA : ∀ j, (A j).IsHermitian)
    (T : Vec m →ₗ[ℝ] Vec t) (x y : Vec d) (i : Fin t) :
    x ⬝ᵥ (combine A T i *ᵥ y) = T (outputs A x y) i := by
  apply matrices_apply
  · intro u v
    exact congrArg T (funext fun j => bilinear_symm (hA j) u v)
  · intro u v w
    rw [← map_add]
    apply congrArg T
    funext j
    exact add_dotProduct _ _ _
  · intro a u v
    rw [← map_smul]
    apply congrArg T
    funext j
    exact smul_dotProduct _ _ _

theorem rank_budget {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian)
    (h : Retrieves A) (hd : r+2 ≤ d) (T : Vec m →ₗ[ℝ] Vec t)
    (hT : Function.Surjective T) (hs : r+1 + ∑ i, (combine A T i).rank ≤ d)
    (e : ℕ) (hr : r = 2^(e+1)) : 2*r+2+t ≤ m := by
  let f := fun i => (combine A T i).mulVecLin
  let G : Vec d →ₗ[ℝ] (∀ i, (f i).range) := LinearMap.pi fun i => (f i).rangeRestrict
  have hk : r+1 ≤ finrank ℝ G.ker := by
    have he := G.finrank_range_add_finrank_ker
    have he' := G.range.finrank_le
    rw [show finrank ℝ (Vec d) = d by simp [Vec]] at he
    rw [Module.finrank_pi_fintype] at he'
    simp only [f, Matrix.finrank_range_mulVecLin] at he'
    have hrank : finrank ℝ G.range ≤ ∑ i, (combine A T i).rank := he'
    have hsum : r+1 + finrank ℝ G.range ≤ d := (Nat.add_le_add_left hrank _).trans hs
    exact Nat.le_of_add_le_add_right (hsum.trans_eq (he.symm.trans (Nat.add_comm _ _)))
  apply common_kernel_bound hA h hd _ e hr
  refine ⟨G.ker, hk,T,hT,fun x y hy => ?_⟩
  funext i
  have he : combine A T i *ᵥ y = 0 := congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hy) i)
  rw [← combine_apply A hA T,he,dotProduct_zero]
  rfl

def select (J : Fin t ↪ Fin m) : Vec m →ₗ[ℝ] Vec t :=
  LinearMap.pi fun i => LinearMap.proj (J i)

theorem select_onto (J : Fin t ↪ Fin m) : Function.Surjective (select J) := by
  intro v
  refine ⟨Function.extend J v (fun _ => 0),?_⟩
  funext i
  exact J.injective.extend_apply v (fun _ => 0) i

theorem combine_select (A : Family ℝ d m) (J : Fin t ↪ Fin m) (i : Fin t) :
    combine A (select J) i = A (J i) := by
  ext a b
  change Pi.single a (1:ℝ) ⬝ᵥ (A (J i) *ᵥ Pi.single b 1) = _
  simp [dotProduct,mulVec,Pi.single_apply]

theorem rank_budget_rows {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian)
    (h : Retrieves A) (hd : r+2 ≤ d) (J : Fin t ↪ Fin m)
    (hs : r+1 + ∑ i, (A (J i)).rank ≤ d)
    (e : ℕ) (hr : r = 2^(e+1)) : 2*r+2+t ≤ m := by
  apply rank_budget hA h hd (select J) (select_onto J) _ e hr
  simpa only [combine_select] using hs

theorem rank_one_pair {A : Family ℝ 7 m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    {i j : Fin m} (hij : i ≠ j) (hi : (A i).rank ≤ 1) (hj : (A j).rank ≤ 1) : 12 ≤ m := by
  let J : Fin 2 ↪ Fin m := ⟨![i,j],by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hij]⟩
  apply rank_budget_rows (r := 4) hA h (by decide) J _ 1 rfl
  rw [Fin.sum_univ_two]
  change 4+1 + ((A i).rank + (A j).rank) ≤ 7
  omega

theorem rank_two_single {A : Family ℝ 7 m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    (i : Fin m) (hi : (A i).rank ≤ 2) : 11 ≤ m := by
  let J : Fin 1 ↪ Fin m := ⟨fun _ => i,Function.injective_of_subsingleton _⟩
  apply rank_budget_rows (r := 4) hA h (by decide) J _ 1 rfl
  simp [J]
  omega

#print axioms rank_budget
#print axioms rank_budget_rows
#print axioms rank_one_pair
#print axioms rank_two_single

end FR11.Fan
