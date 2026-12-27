module
public import RA18.FlagVarIncidence
@[expose] public section

/-! The Boolean up and down operators, their commutator, and their
squared norm bounds between adjacent levels. -/
noncomputable section
open Finset
namespace RA18.Volume.FlagVar
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def up (x : ℝ) (f : Finset ι → ℝ) (S : Finset ι) :=
  x * ∑ i ∈ S, f (S.erase i)

def down (x : ℝ) (f : Finset ι → ℝ) (S : Finset ι) :=
  x * ∑ i ∈ Sᶜ, f (insert i S)

def pairing (s : ℕ) (f g : Finset ι → ℝ) :=
  ∑ S ∈ powersetCard s univ, f S * g S

def energy (s : ℕ) (f : Finset ι → ℝ) :=
  ∑ S ∈ powersetCard s univ, f S ^ 2

omit [DecidableEq ι] in
theorem energy_nn (s : ℕ) (f : Finset ι → ℝ) : 0 ≤ energy s f :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
theorem energy_eq (s : ℕ) (f g : Finset ι → ℝ) (h : ∀ S : Finset ι, S.card = s → f S = g S) :
    energy s f = energy s g :=
  sum_congr rfl fun S hS => by rw [h S (mem_powersetCard.mp hS).2]

omit [DecidableEq ι] in
theorem pairing_self (s : ℕ) (f : Finset ι → ℝ) : pairing s f f = energy s f := by
  simp only [pairing,energy,sq]

omit [DecidableEq ι] in
theorem pairing_swap (s : ℕ) (f g : Finset ι → ℝ) : pairing s f g = pairing s g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem adjoint (x : ℝ) (s : ℕ) (f g : Finset ι → ℝ) :
    pairing s f (down x g) = pairing (s+1) (up x f) g := by
  have h := congrArg (x * ·) (adjacent_sum s (fun X Y => f X * g Y))
  simpa only [pairing,up,down,Finset.mul_sum,Finset.sum_mul,mul_assoc,
    mul_left_comm x] using h

def shift (n s : ℕ) (x : ℝ) : ℝ := (n-2*(s:ℝ))*x^2

theorem commute (x : ℝ) (f : Finset ι → ℝ) (S : Finset ι) :
    down x (up x f) S = up x (down x f) S + shift (Fintype.card ι) S.card x * f S := by
  have hu (i) (hi : i ∈ Sᶜ) :
      up x f (insert i S) = x * (f S + ∑ j ∈ S, f (insert i (S.erase j))) := by
    have hn := mem_compl.mp hi
    rw [up,sum_insert hn,erase_insert hn]
    exact congrArg (x * ·) (congrArg (f S + ·) (sum_congr rfl fun j hj => by
      rw [erase_insert_of_ne (show i ≠ j from fun h => hn (h ▸ hj))]))
  have hd (j) (hj : j ∈ S) :
      down x f (S.erase j) = x * (f S + ∑ i ∈ Sᶜ, f (insert i (S.erase j))) := by
    rw [down,compl_erase,sum_insert (by simpa),insert_erase hj]
  rw [down,sum_congr rfl hu,up,sum_congr rfl hd]
  simp only [← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_compl,
    Nat.cast_sub (card_le_univ S)]
  rw [sum_comm]
  unfold shift
  ring

def ratio (n s : ℕ) (x : ℝ) : ℝ := (n-(s:ℝ)) * (s+1) * x^2

theorem down_le (x : ℝ) (s : ℕ) (f : Finset ι → ℝ) :
    energy s (down x f) ≤ ratio (Fintype.card ι) s x * energy (s+1) f := by
  calc
    _ ≤ x^2 * (Fintype.card ι-(s:ℝ)) *
        ∑ X ∈ powersetCard s univ, ∑ i ∈ Xᶜ, f (insert i X)^2 := by
      rw [energy,Finset.mul_sum]
      refine sum_le_sum fun X hX => ?_
      have h := cs Xᶜ (fun i => f (insert i X))
      rw [card_compl,Nat.cast_sub (card_le_univ X),(mem_powersetCard.mp hX).2] at h
      rw [down,mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by
      rw [adjacent_sum s (fun _ Y => f Y ^ 2)]
      have he (Y : Finset ι) (hy : Y ∈ powersetCard (s+1) univ) :
          (∑ _i ∈ Y, f Y^2) = (s+1:ℝ) * f Y^2 := by
        rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hy).2,Nat.cast_add,Nat.cast_one]
      rw [sum_congr rfl he,← Finset.mul_sum,ratio,energy]
      ring

theorem up_le (x : ℝ) (s : ℕ) (f : Finset ι → ℝ) :
    energy (s+1) (up x f) ≤ ratio (Fintype.card ι) s x * energy s f := by
  calc
    _ ≤ x^2 * (s+1:ℝ) *
        ∑ Y ∈ powersetCard (s+1) univ, ∑ i ∈ Y, f (Y.erase i)^2 := by
      rw [energy,Finset.mul_sum]
      refine sum_le_sum fun Y hY => ?_
      have h := cs Y (fun i => f (Y.erase i))
      rw [(mem_powersetCard.mp hY).2,Nat.cast_add,Nat.cast_one] at h
      rw [up,mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by
      rw [← adjacent_sum s (fun X _ => f X ^ 2)]
      have he (X : Finset ι) (hx : X ∈ powersetCard s univ) :
          (∑ _i ∈ Xᶜ, f X^2) = (Fintype.card ι-(s:ℝ)) * f X^2 := by
        rw [sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ X),
          (mem_powersetCard.mp hx).2]
      rw [sum_congr rfl he,← Finset.mul_sum,ratio,energy]
      ring

#print axioms adjoint
#print axioms commute
#print axioms down_le
#print axioms up_le
end RA18.Volume.FlagVar
