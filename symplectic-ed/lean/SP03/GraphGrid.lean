module
public import SP03.GraphRelation
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! Deterministic rational tests for relations. Schwartz--Zippel gives
an exact implication when the entire parameter grid is used. -/
@[expose] public section
noncomputable section
namespace SP03.Sample
open MvPolynomial
variable {m k : ℕ} {f : GraphPoly m}

def height (m : ℕ) : ℕ := Finset.univ.sup fun i => (chart m i).totalDegree

theorem pull_degree (f : GraphPoly m) :
    (pull m f).totalDegree ≤ f.totalDegree * height m := by
  conv => lhs; rw [as_sum f,map_sum]
  apply totalDegree_finsetSum_le
  intro u hu
  rw [monomial_eq,map_mul,Finsupp.prod,map_prod]
  apply (totalDegree_mul _ _).trans
  have c (a : ℚ) : pull m (C a) = C a := by simp [pull]
  rw [c,totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (le_totalDegree hu))
  simp only [Finsupp.sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [map_pow,show pull m (X i)=chart m i from aeval_X _ _]
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
    (Finset.le_sup (f:=fun i => (chart m i).totalDegree) (Finset.mem_univ i)))

theorem finite_grid {σ : Type} [Fintype σ] (p : MvPolynomial σ ℚ)
    (S : Finset ℚ) (b : p.totalDegree < S.card)
    (e : ∀ x : σ → ℚ, (∀ i, x i ∈ S) → eval x p=0) : p=0 := by
  classical
  by_contra ne
  let r := Fintype.equivFin σ
  let q := rename r p
  have n : q≠0 := (rename_injective _ r.injective).ne ne |>.trans_eq (map_zero _)
  have l : q.totalDegree < S.card := (totalDegree_rename_le _ _).trans_lt b
  have z := schwartz_zippel_totalDegree n S
  have a (x : Fin (Fintype.card σ) → ℚ)
      (h : x ∈ Fintype.piFinset (fun _ => S)) : eval x q=0 := by
    rw [show q = rename r p from rfl,eval_rename]
    exact e _ fun i => Fintype.mem_piFinset.mp h (r i)
  have pos : 0 < S.card := (Nat.zero_le _).trans_lt l
  rw [Finset.filter_true_of_mem a,Fintype.card_piFinset_const,Nat.cast_pow,div_self (by positivity),
    le_div_iff₀ (by positivity),one_mul] at z
  exact (not_le_of_gt l) (by exact_mod_cast z)

def grid (m k : ℕ) : Finset ℚ :=
  (Finset.range (k * height m + 1)).image (fun i : ℕ => (i:ℚ))

def passes (k : ℕ) (f : GraphPoly m) :=
  ∀ p : Params m → ℚ, (∀ i, p i ∈ grid m k) →
    eval (fun i => eval p (chart m i)) f = 0

theorem grid_equivalence (b : f.totalDegree ≤ k) : passes k f ↔ pull m f=0 := by
  have t (p : Params m → ℚ) : eval p (pull m f) = eval (fun i => eval p (chart m i)) f := by
    simp only [← aeval_eq_eval,pull,comp_aeval_apply]
  constructor
  · intro h
    apply finite_grid (pull m f) (grid m k) _ (fun p w => (t p).trans (h p w))
    rw [grid,Finset.card_image_of_injective _ (Nat.cast_injective (R:=ℚ)),Finset.card_range]
    exact Nat.lt_succ_of_le ((pull_degree f).trans (Nat.mul_le_mul_right _ b))
  · intro e p _
    rw [← t,e,map_zero]

def FirstTest (f : GraphPoly m) :=
  f ≠ 0 ∧ passes f.totalDegree f ∧
  ∀ g : GraphPoly m, g.totalDegree < f.totalDegree → passes f.totalDegree g → g=0

theorem firstTest_iff (f : GraphPoly m) : FirstTest f ↔ IsFirst f := by
  rw [FirstTest,grid_equivalence le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h g ne w
    exact le_of_not_gt fun l => ne (h g l ((grid_equivalence l.le).mpr w))
  · intro h g l w
    by_contra n
    exact (h g n ((grid_equivalence l.le).mp w)).not_gt l

theorem grid_exact (m d : ℕ) : GenericCount m d ↔
    ∃ f : GraphPoly m, FirstTest f ∧ valueDegree f=d := by
  constructor
  · intro h
    obtain ⟨f,e⟩ := first_exists m
    exact ⟨f,(firstTest_iff f).mpr e,
      (generic_iff_degree.mp (first_exact e)).symm.trans (generic_iff_degree.mp h)⟩
  · rintro ⟨f,e,rfl⟩
    exact first_exact ((firstTest_iff f).mp e)

theorem grid_disproof {f : GraphPoly 4} (n : f ≠ 0) (h : passes f.totalDegree f)
    (d : valueDegree f < 65664) :
    ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  intro g
  have u := graph_upper n ((grid_equivalence le_rfl).mp h)
  rw [generic_iff_degree.mp (g 4 (by decide)),different.1] at u
  exact d.not_ge u

end SP03.Sample
end
