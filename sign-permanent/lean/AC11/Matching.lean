module
public import AC11.Parity

/-! Cofactor differences and odd numbers of completions on prescribed matchings. -/
@[expose] public section
namespace AC11
open Finset Equiv
noncomputable section
variable {n d : ℕ}

def minor (A : Mat (n+1)) (j : Fin (n+1)) : Mat n :=
  A.submatrix Fin.succ (fun i => swap 0 j i.succ)

def tailMat (A : Mat (n+1)) : Mat n := A.submatrix Fin.succ Fin.succ

theorem laplace (A : Mat (n+1)) : per A = ∑ j, A 0 j * per (minor A j) := by
  unfold per
  rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [Fin.prod_univ_succ,Perm.decomposeFin_symm_apply_zero,
    Perm.decomposeFin_symm_apply_succ,minor,Matrix.submatrix_apply]

theorem corner_diff (A B : Mat (n+1))
    (h : ∀ i j, i ≠ 0 ∨ j ≠ 0 → A i j = B i j) :
    per A - per B = (A 0 0 - B 0 0) * per (tailMat A) := by
  have hm (j) : minor A j = minor B j := by
    ext i k
    exact h _ _ (.inl i.succ_ne_zero)
  rw [laplace,laplace,← sum_sub_distrib,sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [← hm 0, sub_mul]
    simp [minor,tailMat]
  · intro j _ hj
    rw [hm j,h _ _ (.inr hj), sub_self]

def deficit (n : ℕ) := n+1 - 2^level n

theorem deficit_eq (n : ℕ) : 2^level n + deficit n = n+1 :=
  Nat.add_sub_of_le (Nat.pow_log_le_self 2 n.succ_ne_zero)

theorem deficit_le (n : ℕ) : deficit n ≤ n := by
  have := deficit_eq n
  have hp : 0 < 2^level n := by positivity
  omega

theorem step (h : deficit (n+1) ≠ 0) :
    level (n+1) = level n ∧ deficit (n+1) = deficit n + 1 ∧ q (n+1) = 2*q n := by
  have he := deficit_eq (n+1)
  have hl : level (n+1) = level n :=
    le_antisymm (Nat.le_log_of_pow_le (by decide) (by omega)) (level_mono (Nat.le_succ n))
  rw [hl] at he
  have := deficit_eq n
  refine ⟨hl,by omega,?_⟩
  have := level_le n
  rw [q,q,expQ,expQ,hl,show n+1-level n = n-level n+1 by omega,pow_succ,mul_comm]

theorem transition (h : deficit (n+1) = 0) : q (n+1) = q n := by
  have he := deficit_eq (n+1)
  rw [h,add_zero] at he
  have hu : n+1 < 2^(level (n+1)) := by omega
  have hl : level n < level (n+1) := Nat.log_lt_of_lt_pow n.succ_ne_zero hu
  have hr : level (n+1) ≤ level n+1 := by
    have hx : n+1 < 2^(level n + 1) := Nat.lt_pow_succ_log_self (by decide) _
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    omega
  rw [q,q,expQ,expQ,show n+1-level (n+1) = n-level n by omega]

def normPer (A : Mat n) : ℤ := per A / q n

theorem normalize {A : Mat n} (h : Sign A) : q n * normPer A = per A :=
  Int.mul_ediv_cancel' (divisibility h)

theorem normalized_diff (h : deficit (n+1) ≠ 0) {A B : Mat (n+1)}
    (ha : Sign A) (hb : Sign B) (he : ∀ i j, i ≠ 0 ∨ j ≠ 0 → A i j = B i j)
    (hp : A 0 0 = 1) (hm : B 0 0 = -1) :
    normPer A - normPer B = normPer (tailMat A) := by
  apply mul_left_cancel₀ (q_pos (n+1)).ne'
  rw [mul_sub,normalize ha,normalize hb,corner_diff A B he,hp,hm,(step h).2.2,mul_assoc,
    normalize (A := tailMat A) (fun i j => ha _ _)]
  norm_num

def bitSign (b : Bool) : ℤ := if b then 1 else -1

def mask (A : Mat n) (x : Fin d → Bool) : Mat n := Matrix.of fun i j =>
  if h : i.val < d then (if i = j then bitSign (x ⟨i,h⟩) else A i j) else A i j

theorem mask_sign {A : Mat n} (ha : Sign A) (x : Fin d → Bool) : Sign (mask A x) := by
  intro i j
  simp only [mask,Matrix.of_apply, bitSign]
  split_ifs <;> first | exact ha i j | simp

theorem cons_plus (b : Bool) (x : Fin d → Bool) (i : ℕ) (h : i+1 < d+1) :
    Fin.cons (α := fun _ => Bool) b x ⟨i+1,h⟩ = x ⟨i, Nat.lt_of_succ_lt_succ h⟩ :=
  Fin.cons_succ (α := fun _ => Bool) b x ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem mask_tail (A : Mat (n+1)) (b : Bool) (x : Fin d → Bool) :
    tailMat (mask A (Fin.cons (α := fun _ => Bool) b x)) = mask (tailMat A) x := by
  ext i j
  simp [mask,tailMat,Fin.succ_inj,cons_plus]

theorem mask_other (A : Mat (n+1)) (x : Fin d → Bool)
    (i j : Fin (n+1)) (h : i ≠ 0 ∨ j ≠ 0) :
    mask A (Fin.cons (α := fun _ => Bool) true x) i j =
      mask A (Fin.cons (α := fun _ => Bool) false x) i j := by
  cases i using Fin.cases with
  | zero => simp [mask,Ne.symm (h.resolve_left (not_not.mpr rfl))]
  | succ i => simp [mask,cons_plus]

theorem mask_diff (h : deficit (n+1) ≠ 0) {A : Mat (n+1)} (ha : Sign A) (x : Fin d → Bool) :
    normPer (mask A (Fin.cons (α := fun _ => Bool) true x)) -
    normPer (mask A (Fin.cons (α := fun _ => Bool) false x)) = normPer (mask (tailMat A) x) := by
  rw [normalized_diff h (mask_sign ha _) (mask_sign ha _) (mask_other A x)
    (by simp [mask,bitSign]) (by simp [mask,bitSign]),mask_tail]

theorem sharp_iff {A : Mat n} (h : Sign A) : Sharp A ↔ normPer A % 2 = 1 := by
  rw [Sharp,mul_comm 2, ← Int.two_dvd_ne_zero]
  apply not_congr
  rw [← mul_dvd_mul_iff_left (b := (2 : ℤ)) (q_pos n).ne',normalize h]

def countSharp (A : Mat n) (d : ℕ) : ℕ :=
  (univ.filter fun x : Fin d → Bool => normPer (mask A x) % 2 = 1).card

theorem count_as_sum (A : Mat n) (d : ℕ) : (countSharp A d : ℤ) =
    ∑ x : Fin d → Bool, normPer (mask A x) % 2 := by
  rw [countSharp, ← sum_boole]
  apply sum_congr rfl
  intro x _
  split <;> omega

theorem count_step {A : Mat (n+1)} (ha : Sign A) (h : deficit (n+1) ≠ 0) (d : ℕ) :
    2 ∣ (countSharp A (d+1) : ℤ) - countSharp (tailMat A) d := by
  rw [count_as_sum,count_as_sum, ← (Fin.consEquiv (n := d) (fun _ => Bool)).sum_comp,
    Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,← sum_sub_distrib]
  apply dvd_sum
  intro x _
  simp only [Fin.consEquiv_apply]
  have := mask_diff h ha x
  omega

theorem odd_matching {A : Mat n} (ha : Sign A) (hd : d = deficit n) :
    countSharp A d % 2 = 1 := by
  induction d generalizing n with
  | zero =>
    have hf : n+1 = 2^level n := by have := deficit_eq n; omega
    have he (x : Fin 0 → Bool) : normPer (mask A x) % 2 = 1 :=
      (sharp_iff (mask_sign ha x)).mp (boundary_sharp (mask_sign ha x) hf)
    simp [countSharp,he]
  | succ d ih =>
    cases n with
    | zero => have := deficit_le 0; omega
    | succ n =>
      have hn : deficit (n+1) ≠ 0 := by omega
      have hs := (step hn).2.1
      have hi := ih (A := tailMat A) (fun i j => ha _ _) (by omega)
      have := count_step ha hn d
      omega

/-- The selected coordinates are (ρ i, κ i), for 0 ≤ i < d, with arbitrary
row and column orderings. Return a matrix in the original coordinates. -/
def matched (A : Mat n) (ρ κ : Perm (Fin n)) (x : Fin d → Bool) : Mat n :=
  (mask (A.submatrix ρ κ) x).submatrix ρ.symm κ.symm

theorem permute_per (A : Mat n) (ρ κ : Perm (Fin n)) :
    per (A.submatrix ρ κ) = per A := by
  rw [per_eq_permanent,per_eq_permanent]
  exact (Matrix.permanent_permute_rows κ (A.submatrix ρ id)).trans
    (Matrix.permanent_permute_cols ρ A)

theorem matching_completion {A : Mat n} (ha : Sign A) (ρ κ : Perm (Fin n)) :
    ∃ x : Fin (deficit n) → Bool, Sign (matched A ρ κ x) ∧ Sharp (matched A ρ κ x) := by
  have hr : Sign (A.submatrix ρ κ) := fun i j => ha _ _
  have ho := odd_matching hr rfl
  have hh : 0 < countSharp (A.submatrix ρ κ) (deficit n) := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hh
  have hm := mask_sign hr x
  refine ⟨x,fun i j => hm _ _,?_⟩
  rw [Sharp,matched,permute_per]
  exact (sharp_iff hm).mpr (mem_filter.mp hx).2

end
end AC11
