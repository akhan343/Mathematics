module
public import RA18.FlagVarOperators
@[expose] public section

/-! A residual for the squared volumes that controls simultaneous
near-eigenvector conditions on adjacent levels. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar
open RA18.Volume.Flags (vol)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

def level (A : Frame ι r) (x : ℝ) (l : ℕ) (S : Finset ι) :=
  (l.factorial:ℝ) * x^l * vol A S

def residual (A : Frame ι r) (x : ℝ) (l : ℕ) :=
  up x (level A x (l+1)) - level A x l

def drift (A : Frame ι r) (x : ℝ) (l k : ℕ) :=
  (up x)^[k] (level A x (l+k)) - level A x l

def M (A : Frame ι r) (l : ℕ) := coeff A (fun _ => 1) (r-l)

theorem M_eq (A : Frame ι r) (l : ℕ) :
    M A l = ∑ S ∈ powersetCard (r-l) univ, vol A S ^ 2 := by
  simp only [M,coeff,sqmass,prod_const_one,one_mul,vol]

theorem M_nn (A : Frame ι r) (l : ℕ) : 0 ≤ M A l := by
  rw [M_eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem energy_level (A : Frame ι r) (x : ℝ) (l : ℕ) :
    energy (r-l) (level A x l) = (l.factorial:ℝ)^2 * (x^2)^l * M A l := by
  rw [M_eq,energy,Finset.mul_sum]
  exact sum_congr rfl fun S _ => by rw [level,mul_pow,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]

theorem down_level (A : Frame ι r) (ha : isotropic A (fun _ => 1))
    (x : ℝ) (l : ℕ) (hl : l < r) (S : Finset ι) (hs : S.card = r-(l+1)) :
    down x (level A x l) S = level A x (l+1) S := by
  have h := Flags.vol_extend A (fun _ => 1) (fun _ => one_pos) ha S
  rw [show r-S.card = l+1 by omega] at h
  have he : (∑ i ∈ Sᶜ, vol A (insert i S)) = ((l+1:ℕ):ℝ) * vol A S := by
    rw [← h]
    simp [show Sᶜ = univ.filter (fun i => i ∉ S) by ext; simp,sum_filter]
  simp only [down,level,← Finset.mul_sum,he,Nat.factorial_succ,Nat.cast_mul]
  ring

theorem down_level_energy (A : Frame ι r) (ha : isotropic A (fun _ => 1))
    (x : ℝ) (l : ℕ) (hl : l < r) :
    energy (r-(l+1)) (down x (level A x l)) =
      energy (r-(l+1)) (level A x (l+1)) :=
  energy_eq _ _ _ (down_level A ha x l hl)

omit [Fintype ι] in
theorem drift_succ (A : Frame ι r) (x : ℝ) (l k : ℕ) :
    drift A x l (k+1) = up x (drift A x (l+1) k) + residual A x l := by
  ext S
  simp only [drift,residual,Function.iterate_succ_apply',Pi.sub_apply,Pi.add_apply,up,
    Nat.add_right_comm l 1 k,Nat.add_assoc,sum_sub_distrib]
  ring

theorem residual_succ (A : Frame ι r) (ha : isotropic A (fun _ => 1))
    (x : ℝ) (l : ℕ) (hl : l+1 < r) (S : Finset ι) (hs : S.card = r-(l+1)) :
    residual A x (l+1) S = down x (residual A x l) S -
      shift (Fintype.card ι) (r-(l+1)) x * level A x (l+1) S := by
  have hh : up x (down x (level A x (l+1))) S = up x (level A x (l+1+1)) S := by
    unfold up
    congr 1
    refine sum_congr rfl fun i hi => down_level A ha x _ hl _ ?_
    rw [card_erase_of_mem hi]; omega
  have he : down x (residual A x l) S =
      down x (up x (level A x (l+1))) S - down x (level A x l) S := by
    simp only [down,residual,Pi.sub_apply,sum_sub_distrib,mul_sub]
  rw [he,commute,hs,hh,down_level A ha _ _ (by omega) _ hs,residual,Pi.sub_apply]
  ring

#print axioms drift_succ
#print axioms residual_succ
end RA18.Volume.FlagVar
