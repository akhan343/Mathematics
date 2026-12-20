module
public import AC11.Lift

/-! An integer polarization identity with all sign vectors included. -/
@[expose] public section
namespace AC11
open Finset Equiv
noncomputable section
variable {n : ℕ}

theorem bit_sq (b : Bool) : bitSign b * bitSign b = 1 := by cases b <;> decide
theorem bit_neg (b : Bool) : bitSign (!b) = -bitSign b := by cases b <;> decide

def polar {ι : Type} [Fintype ι] (x : ι → Bool) := ∏ j, bitSign (x j)

theorem missing_column (f : Fin n → Fin n) (hf : ¬Function.Bijective f) :
    (∑ x : Fin n → Bool, polar x * ∏ i, bitSign (x (f i))) = 0 := by
  have hns : ¬Function.Surjective f := fun h =>
    hf ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨h,rfl⟩)
  obtain ⟨j,hj⟩ := not_forall.mp hns
  let flip (x : Fin n → Bool) (i : Fin n) := if i = j then !x i else x i
  have hinv : Function.Involutive flip := by
    intro x
    ext i
    by_cases h : i = j <;> simp [flip,h]
  let e : Perm (Fin n → Bool) := ⟨flip,flip,hinv,hinv⟩
  have h := Equiv.sum_comp e (fun x => polar x * ∏ i, bitSign (x (f i)))
  have he (x) : polar (e x) * (∏ i, bitSign (e x (f i))) =
      -(polar x * ∏ i, bitSign (x (f i))) := by
    have hp : polar (e x) = -polar x := by
      unfold polar
      rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ (fun i => bitSign (x i)) (mem_univ j)]
      have hj' : bitSign (e x j) = -bitSign (x j) := by
        change bitSign (flip x j) = _
        simp [flip,bit_neg]
      rw [hj',neg_mul]
      congr 2
      exact prod_congr rfl fun i hi => by
        change bitSign (flip x i) = _
        simp [flip,(mem_erase.mp hi).1]
    rw [hp,neg_mul]
    congr 2
    exact prod_congr rfl fun i _ => by
      change bitSign (flip x (f i)) = _
      simp [flip,show f i ≠ j from fun h => hj ⟨i,h⟩]
  simp only [he,sum_neg_distrib] at h
  omega

theorem glynn (A : Mat n) :
    (∑ x : Fin n → Bool, polar x * ∏ i, ∑ j, A i j * bitSign (x j)) =
      2^n * per A := by
  classical
  have hh (x : Fin n → Bool) := Fintype.prod_sum (κ := fun _ : Fin n => Fin n) (fun i j => A i j * bitSign (x j))
  simp only [hh, mul_sum]
  rw [sum_comm]
  let g (f : Fin n → Fin n) := ∑ x : Fin n → Bool, polar x * ∏ i, A i (f i) * bitSign (x (f i))
  change (∑ f, g f) = _
  let S := univ.filter fun f : Fin n → Fin n => Function.Bijective f
  have hz : ∑ f ∈ S, g f = ∑ f, g f := by
    apply sum_subset (filter_subset _ _)
    intro f _ hf
    have hn : ¬Function.Bijective f := by simpa [S] using hf
    have he := congrArg ((∏ i, A i (f i)) * ·) (missing_column f hn)
    simpa only [g,prod_mul_distrib,mul_sum,mul_zero,mul_left_comm] using he
  rw [← hz,per,mul_sum]
  symm
  apply sum_bij (fun (σ : Perm (Fin n)) _ => (σ : Fin n → Fin n))
  · exact fun σ _ => mem_filter.mpr ⟨mem_univ _,σ.bijective⟩
  · exact fun σ _ τ _ h => Equiv.ext (congrFun h)
  · exact fun f hf => ⟨Equiv.ofBijective f (mem_filter.mp hf).2,mem_univ _,rfl⟩
  intro σ _
  have he (x : Fin n → Bool) : polar x * (∏ i, A i (σ i) * bitSign (x (σ i))) =
      ∏ i, A i (σ i) := by
    have hh : (∏ i, bitSign (x (σ i))) = polar x :=
      Equiv.prod_comp σ (fun j => bitSign (x j))
    rw [prod_mul_distrib,hh,mul_left_comm]
    simp [polar,← prod_mul_distrib,bit_sq]
  simp only [g,he,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

def relabel {R C : Type} (r : Fin n ≃ R) (c : Fin n ≃ C) (A : R → C → ℤ) : Mat n :=
  Matrix.of fun i j => A (r i) (c j)

theorem glynn_relabel {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
    (r : Fin n ≃ R) (c : Fin n ≃ C) (A : R → C → ℤ) :
    (∑ x : C → Bool, polar x * ∏ i, ∑ j, A i j * bitSign (x j)) =
      2^n * per (relabel r c A) := by
  rw [← glynn]
  apply Fintype.sum_equiv (c.symm.arrowCongr (Equiv.refl Bool))
  intro x
  simp only [Equiv.arrowCongr_apply,Equiv.symm_symm,relabel,Matrix.of_apply]
  congr 1
  · exact (Equiv.prod_comp c (fun j => bitSign (x j))).symm
  · symm
    apply Fintype.prod_equiv r
    exact fun i => Equiv.sum_comp c (fun j => A (r i) j * bitSign (x j))

end
end AC11
