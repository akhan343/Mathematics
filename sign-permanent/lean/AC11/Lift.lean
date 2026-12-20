module
public import AC11.Threshold
/-! Two exact border constructions, with explicit symmetry hypotheses. -/
@[expose] public section
namespace AC11
open Finset Equiv
noncomputable section
variable {n : ℕ}

def border (A : Mat n) (u v : Fin n → ℤ) (z : ℤ) : Mat (n+1) :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n+1) → ℤ)
    (Fin.cons (α := fun _ => ℤ) z v) fun i => Fin.cons (α := fun _ => ℤ) (u i) (A i))

@[simp] theorem border00 (A : Mat n) u v z : border A u v z 0 0 = z := by simp [border]
@[simp] theorem border0 (A : Mat n) u v z (j : Fin n) :
    border A u v z 0 j.succ = v j := by simp [border]
@[simp] theorem border1 (A : Mat n) u v z (i : Fin n) :
    border A u v z i.succ 0 = u i := by simp [border]
@[simp] theorem border2 (A : Mat n) u v z (i j : Fin n) :
    border A u v z i.succ j.succ = A i j := by simp [border]

theorem border_sign {A : Mat n} (ha : Sign A) {u v : Fin n → ℤ}
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ j, v j = 1 ∨ v j = -1) :
    Sign (border A u v 1) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [hu,hv,ha _ _]

theorem border_sub (A : Mat n) (u v : Fin n → ℤ) :
    per (border A u v 1) - per (border A u v (-1)) = 2*per A := by
  have ht : tailMat (border A u v 1) = A := by ext; simp [tailMat]
  rw [corner_diff,ht,border00,border00]
  · norm_num
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all

def up (σ : Perm (Fin n)) : Perm (Fin (n+1)) := Perm.decomposeFin.symm (0,σ)

@[simp] theorem up0 (σ : Perm (Fin n)) : up σ 0 = 0 := by simp [up]
@[simp] theorem upS (σ : Perm (Fin n)) (i : Fin n) :
    up σ i.succ = (σ i).succ := by simp [up]

theorem opposite (A B : Mat (n+1)) (ρ κ : Perm (Fin (n+1)))
    (h0 : ∀ i, A (ρ i) (κ 0) = - B i 0)
    (h1 : ∀ i (j : Fin n), A (ρ i) (κ j.succ) = B i j.succ) :
    per A = -per B := by
  rw [← permute_per A ρ κ, per_eq_permanent, per_eq_permanent, Matrix.permanent,
    Matrix.permanent, ← sum_neg_distrib]
  apply sum_congr rfl
  intro σ _
  simp only [Fin.prod_univ_succ,Matrix.submatrix_apply,h0,h1,neg_mul]

/-- An antisymmetric column and invariant row across a simultaneous symmetry. -/
theorem preserve {A : Mat n} {u v : Fin n → ℤ} (ρ κ : Perm (Fin n))
    (hs : ∀ i j, A (ρ i) (κ j) = A i j)
    (hu : ∀ i, u (ρ i) = -u i) (hv : ∀ j, v (κ j) = v j) :
    per (border A u v 1) = per A := by
  have ho : per (border A u v 1) = -per (border A u v (-1)) := by
    apply opposite _ _ (up ρ) (up κ)
    · intro i; cases i using Fin.cases <;> simp [hu]
    · intro i j; cases i using Fin.cases <;> simp [hs,hv]
  have := border_sub A u v
  omega

/-- A fixed row is cloned. The other rows come in orbits alternating in sign. -/
theorem double_per {A : Mat n} {u : Fin n → ℤ} (ρ κ : Perm (Fin n)) (r : Fin n)
    (hs : ∀ i j, A (ρ i) (κ j) = A i j) (hr : ρ r = r)
    (hu : ∀ i, i ≠ r → u (ρ i) = -u i) (hur : u r = 1) :
    per (border A u (A r) 1) = 2*per A := by
  let B := border A u (A r) (-1)
  have hr' (j) : A r (κ j) = A r j := by simpa [hr] using hs r j
  have ho : per B = -per B := by
    apply opposite _ _ (up ρ * swap 0 r.succ) (up κ)
    · intro i
      cases i using Fin.cases with
      | zero => simp [B,hr,hur]
      | succ i =>
        by_cases hi : i = r
        · simp [B,hi,hur]
        · simp [B,swap_apply_of_ne_of_ne i.succ_ne_zero (mt Fin.succ_inj.mp hi), hu i hi]
    · intro i j
      cases i using Fin.cases with
      | zero => simp [B,hr,hr']
      | succ i =>
        by_cases hi : i = r
        · simp [B,hi,hr']
        · simp [B,swap_apply_of_ne_of_ne i.succ_ne_zero (mt Fin.succ_inj.mp hi),hs]
  have hh : per (border A u (A r) 1) - per B = 2*per A := border_sub A u (A r)
  omega

def orientation (ρ : Perm (Fin n)) (i : Fin n) : ℤ := if ρ i < i then -1 else 1

theorem orientation_sign (ρ : Perm (Fin n)) (i : Fin n) :
    orientation ρ i = 1 ∨ orientation ρ i = -1 := by unfold orientation; split <;> simp

theorem anti {ρ : Perm (Fin n)} (h : Function.Involutive ρ) (i : Fin n) (hi : ρ i ≠ i) :
    orientation ρ (ρ i) = -orientation ρ i := by
  simp only [orientation,h i]
  rcases lt_or_gt_of_ne hi with h|h <;> simp [h,not_lt.mpr h.le]

theorem lift_boundary {A : Mat n} (ha : Sign A) (he : per A = q n)
    (ρ κ : Perm (Fin n)) (hs : ∀ i j, A (ρ i) (κ j) = A i j)
    (ht : Function.Involutive ρ) (hf : ∀ i, ρ i ≠ i)
    (hd : deficit (n+1) = 0) : IsLeast (positiveValues (n+1)) (q (n+1)) := by
  rw [minimum_iff]
  refine ⟨border A (orientation ρ) (fun _ => 1) 1,
    border_sign ha (orientation_sign ρ) (fun _ => .inl rfl),?_⟩
  rw [preserve ρ κ hs (fun i => anti ht i (hf i)) (fun _ => rfl),he,transition hd]

theorem lift_regular {A : Mat n} (ha : Sign A) (he : per A = q n)
    (ρ κ : Perm (Fin n)) (hs : ∀ i j, A (ρ i) (κ j) = A i j)
    (ht : Function.Involutive ρ) (r : Fin n) (hr : ρ r = r) (hf : ∀ i, ρ i = i → i = r)
    (hd : deficit (n+1) ≠ 0) : IsLeast (positiveValues (n+1)) (q (n+1)) := by
  rw [minimum_iff]
  refine ⟨border A (orientation ρ) (A r) 1, border_sign ha (orientation_sign ρ) (ha r),?_⟩
  rw [double_per ρ κ r hs hr (fun i hi => anti ht i (mt (hf i) hi))
    (by simp [orientation,hr]),he,(step hd).2.2]

end
end AC11
