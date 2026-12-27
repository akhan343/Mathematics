module
public import RA18.FlagVarUnit
@[expose] public section

/-! Subset conventions for the finite nonconcentration inequality. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

omit [Fintype ι] in
theorem det_single (A : Frame ι r) (i : ι) :
    (rowGram A {i}).det = d A i := by
  let e : Unique (↥({i} : Finset ι)) :=
    ⟨⟨⟨i,by simp⟩⟩,fun k => Subtype.ext (mem_singleton.mp k.property)⟩
  rw [det_unique]
  rfl

omit [Fintype ι] in
theorem det_double (A : Frame ι r) (i j : ι) (h : i ≠ j) :
    (rowGram A {i,j}).det = dbl A i j := by
  let f : Fin 2 → ↥({i,j} : Finset ι) := ![⟨i,by simp⟩,⟨j,by simp⟩]
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [card_pair h]⟩
    intro a b hab
    have he := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  let e := Equiv.ofBijective f hbij
  rw [← det_submatrix_equiv_self e,det_fin_two]
  change d A i * d A j - (A i ⬝ᵥ A j)*(A j ⬝ᵥ A i) = _
  rw [dotProduct_comm (A j),dbl,sq]

theorem double_sum (f : Finset ι → ℝ) :
    (∑ i, ∑ j, if i = j then 0 else f {i,j}) =
      2 * ∑ S ∈ powersetCard 2 univ, f S := by
  let C := powersetCard 2 (univ : Finset ι)
  let g := fun (i j : ι) (S : Finset ι) =>
    if i ∈ S then (if j ∈ S.erase i then f S else 0) else 0
  have h (i j : ι) : (if i = j then 0 else f {i,j}) = ∑ S ∈ C, g i j S := by
    by_cases hij : i = j
    · subst j
      simp [g]
    have hm : ({i,j}:Finset ι) ∈ C :=
      mem_powersetCard.mpr ⟨subset_univ _,card_pair hij⟩
    rw [sum_eq_single_of_mem {i,j} hm]
    · simp [g,hij,Ne.symm hij]
    intro S hS hn
    unfold g
    split_ifs with hi hj
    · exact False.elim (hn (eq_of_subset_of_card_le (by
        simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hi (mem_erase.mp hj).2 : ({i,j}:Finset ι) ⊆ S)
        (by rw [card_pair hij,(mem_powersetCard.mp hS).2])).symm)
    all_goals rfl
  simp_rw [h]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hc := (mem_powersetCard.mp hS).2
  have hh (i) : ∑ j, g i j S = if i ∈ S then f S else 0 := by
    by_cases hi : i ∈ S
    · simp only [g,ite_eq_left hi,sum_ite_mem,univ_inter,sum_const,card_erase_of_mem hi,hc]
      norm_num
    simp [g,hi]
  simp_rw [hh]
  rw [sum_ite_mem,univ_inter,sum_const,hc]
  norm_num

def factorialProd (l k : ℕ) : ℝ :=
  (k.factorial:ℝ) * (l+k).factorial / l.factorial

def score (A : Frame ι r) (l k : ℕ) (J : Finset ι) :=
  factorialProd l k * ∑ T ∈ powersetCard (l+k) univ with J ⊆ T, (rowGram A T).det

def defect (A : Frame ι r) (l k : ℕ) :=
  ∑ J ∈ powersetCard l univ, |score A l k J - (rowGram A J).det|

def moment (A : Frame ι r) (k : ℕ) := (k.factorial:ℝ)^2 * ej A k

theorem defect_zero (A : Frame ι r) (k : ℕ) :
    defect A 0 k = |moment A k - 1| := by
  have hz : (rowGram A ∅).det = 1 := det_isEmpty
  simp [defect,score,powersetCard_zero,factorialProd,ej,moment,hz,sq]

theorem defect_one (A : Frame ι r) :
    20 * defect A 1 19 =
      ∑ i, |(Nat.factorial 20:ℝ)^2 *
        oneMass (powersetCard 20 univ) (fun S => (rowGram A S).det) i -
         20*d A i| := by
  rw [defect,powersetCard_one,sum_map,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change 20 * |score A 1 19 {i} - (rowGram A {i}).det| = _
  rw [show ∀ t : ℝ, 20*|t| = |20*t| from fun t => by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 20)]]
  congr 1
  simp only [score,oneMass,singleton_subset_iff,det_single,factorialProd]
  norm_num [Nat.factorial]; ring

theorem defect_two (A : Frame ι r) :
    1520 * defect A 2 18 = ∑ i, ∑ j,
      |(Nat.factorial 20:ℝ)^2 * (if i = j then 0 else
        twoMass (powersetCard 20 univ) (fun S => (rowGram A S).det) i j) -
         760*dbl A i j| := by
  rw [defect,show (1520:ℝ) = 760*2 by norm_num,mul_assoc,← double_sum]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [dbl,d,sq]
  rw [ite_eq_right h,ite_eq_right h,det_double _ _ _ h]
  rw [show ∀ t : ℝ, 760*|t| = |760*t| from fun t => by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 760)]]
  congr 1
  simp only [score,twoMass,insert_subset_iff,singleton_subset_iff,factorialProd]
  norm_num [Nat.factorial]; ring

#print axioms defect_zero
#print axioms defect_one
#print axioms defect_two
end RA18.Volume.FlagVar
