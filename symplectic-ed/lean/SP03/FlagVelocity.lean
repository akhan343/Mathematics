module
public import SP03.FlagCommutator

/-! The extension equations define an invariant tangent space. The differential of the diagonal field is an automorphism there. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Module
variable {P Q : Plane n} {M : ComplexMat n}

theorem form_add_left (M : ComplexMat n) (x y z : Space n) :
    form M (x+y) z = form M x z + form M y z := by
  simp only [form,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem form_add_right (M : ComplexMat n) (x y z : Space n) :
    form M x (y+z) = form M x y + form M x z := by
  simp only [form,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem form_smul_left (M : ComplexMat n) (t : ℂ) (x y : Space n) :
    form M (t • x) y = t*form M x y := by
  simp only [form,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem form_smul_right (M : ComplexMat n) (t : ℂ) (x y : Space n) :
    form M x (t • y) = t*form M x y := by
  simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

def invariant (M : ComplexMat n) :=
  ∀ x y, form M (diagField n x) y + form M x (diagField n y) = 0

theorem invariant_of {M : ComplexMat n} (e : ∀ i j, M i j = 0 ↔ j≠i.swap) :
    invariant M := by
  intro x y
  simp only [form,diag_apply,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  by_cases r : j=i.swap
  · subst j; rw [weight_swap];ring
  · simp [(e i j).mpr r]

def tangent (M : ComplexMat n) (P Q : Plane n) (A B : EndSpace n) :=
  ∀ x ∈ P, ∀ y ∈ Q, form M (A x) y + form M x (B y) = 0

theorem tangent_zero (M : ComplexMat n) (P Q : Plane n) : tangent M P Q 0 0 := by
  intro x _ y _
  simp [form]

theorem tangent_add {A B C D : EndSpace n}
    (a : tangent M P Q A B) (b : tangent M P Q C D) :
    tangent M P Q (A+C) (B+D) := by
  intro x h y e
  rw [LinearMap.add_apply,LinearMap.add_apply,form_add_left,form_add_right]
  linear_combination a x h y e + b x h y e

theorem tangent_smul {A B : EndSpace n} (c : ℂ) (a : tangent M P Q A B) :
    tangent M P Q (c • A) (c • B) := by
  intro x h y e
  rw [LinearMap.smul_apply,LinearMap.smul_apply,form_smul_left,form_smul_right,
    ← mul_add,a x h y e,mul_zero]

theorem tangent_bracket {A B : EndSpace n} (u : preserves P (diagField n))
    (v : preserves Q (diagField n)) (a : invariant M) (t : tangent M P Q A B) :
    tangent M P Q (bracket n A) (bracket n B) := by
  intro x h y e
  change form M (diagField n (A x)-A (diagField n x)) y +
      form M x (diagField n (B y)-B (diagField n y)) = 0
  rw [sub_eq_add_neg,sub_eq_add_neg,← neg_one_smul ℂ (A _),← neg_one_smul ℂ (B _),
    form_add_left,form_add_right,form_smul_left,form_smul_right]
  linear_combination a (A x) y + a x (B y) - t x h _ (v y e) - t _ (u x h) y e

def lifts (D E F : ComplexMat n) (P Q : Plane n) : Submodule ℂ (Motions n) where
  carrier := {z | tangent D P P z.1 z.1 ∧ tangent E Q Q z.2 z.2 ∧ tangent F P Q z.1 z.2}
  zero_mem' := ⟨tangent_zero _ _ _, tangent_zero _ _ _, tangent_zero _ _ _⟩
  add_mem' := fun a b => ⟨tangent_add a.1 b.1,tangent_add a.2.1 b.2.1,tangent_add a.2.2 b.2.2⟩
  smul_mem' := fun c _ a => ⟨tangent_smul c a.1,tangent_smul c a.2.1,tangent_smul c a.2.2⟩

def velocities (D E F : ComplexMat n) (P Q : Plane n) : Submodule ℂ (Changes P Q) :=
  (lifts D E F P Q).map (vertical P Q).mkQ

theorem field_tangent {D E F : ComplexMat n} (d : invariant D) (e : invariant E) (f : invariant F)
    (P Q : Plane n) : (diagField n,diagField n) ∈ lifts D E F P Q :=
  ⟨fun x _ y _ => d x y,fun x _ y _ => e x y,fun x _ y _ => f x y⟩

theorem restricts {D E F : ComplexMat n} (d : invariant D) (e : invariant E) (f : invariant F)
    (u : preserves P (diagField n)) (v : preserves Q (diagField n)) :
    ∀ z ∈ velocities D E F P Q, linField u v z ∈ velocities D E F P Q := by
  rintro _ ⟨x,h,rfl⟩
  exact ⟨derivField n x,⟨tangent_bracket u u d h.1,tangent_bracket v v e h.2.1,
    tangent_bracket u v f h.2.2⟩,rfl⟩

theorem simple {D E F : ComplexMat n} (d : invariant D) (e : invariant E) (f : invariant F)
    (u : preserves P (diagField n)) (v : preserves Q (diagField n)) :
    Function.Bijective ((linField u v).restrict (restricts d e f u v)) :=
  simple_invariant u v (restricts d e f u v)

end SP03.Series.Flags
end
