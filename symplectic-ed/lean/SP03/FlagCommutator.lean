module
public import SP03.FlagField

/-! The linearization of the diagonal field acts invertibly on every invariant subspace of the tangent space at a fixed pair. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Module
variable {P Q : Plane n}

def bracket (n : ℕ) : EndSpace n →ₗ[ℂ] EndSpace n where
  toFun A := diagField n * A - A * diagField n
  map_add' a b := by rw [mul_add,add_mul]; abel
  map_smul' c a := by simp [smul_sub]

theorem bracket_axis (A : EndSpace n) (i j : Idx n) :
    (bracket n A) (Pi.single i 1) j =
      (weight j - weight i) * A (Pi.single i 1) j := by
  have e : diagField n (Pi.single i 1) = weight i • Pi.single i (1:ℂ) := by
    ext k
    by_cases h : k=i <;> simp [h]
  change diagField n (A (Pi.single i 1)) j - A (diagField n (Pi.single i 1)) j = _
  rw [e,map_smul,Pi.smul_apply,diag_apply,smul_eq_mul,sub_mul]

theorem preserves_bracket (a : preserves P (diagField n)) (A : EndSpace n) :
    preserves P (bracket n A) ↔ preserves P A := by
  constructor
  · intro b
    refine from_axes ?_ (fun _ e _ h => project_axis a e h)
    intro i e
    have u := b _ e
    rw [← coord_support ((diag_iff _).mp a)] at u e ⊢
    intro j v
    have t := u j v
    rw [bracket_axis] at t
    have z : j ≠ i := fun r => v (r.symm ▸ ((coord_axis _ _).mp e))
    exact (mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr (weight_inj.ne z))
  · intro b x e
    exact P.sub_mem (a _ (b _ e)) (b _ (a _ e))

abbrev Motions (n : ℕ) := EndSpace n × EndSpace n

def vertical (P Q : Plane n) : Submodule ℂ (Motions n) where
  carrier := {z | preserves P z.1 ∧ preserves Q z.2}
  zero_mem' := ⟨fun _ _ => P.zero_mem, fun _ _ => Q.zero_mem⟩
  add_mem' := fun a b => ⟨fun _ e => P.add_mem (a.1 _ e) (b.1 _ e),
    fun _ e => Q.add_mem (a.2 _ e) (b.2 _ e)⟩
  smul_mem' := fun c _ a => ⟨fun _ e => P.smul_mem c (a.1 _ e), fun _ e => Q.smul_mem c (a.2 _ e)⟩

def derivField (n : ℕ) := (bracket n).prodMap (bracket n)

theorem preserves_vertical (a : preserves P (diagField n)) (b : preserves Q (diagField n))
    (z : Motions n) : derivField n z ∈ vertical P Q ↔ z ∈ vertical P Q :=
  and_congr (preserves_bracket a z.1) (preserves_bracket b z.2)

abbrev Changes (P Q : Plane n) := Motions n ⧸ vertical P Q

def linField (a : preserves P (diagField n)) (b : preserves Q (diagField n)) :
    Module.End ℂ (Changes P Q) :=
  (vertical P Q).mapQ (vertical P Q) (derivField n)
    (fun z h => (preserves_vertical a b z).mpr h)

theorem lin_inj (a : preserves P (diagField n)) (b : preserves Q (diagField n)) :
    Function.Injective (linField a b) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    rw [linField,Submodule.mapQ_apply,Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero]
    exact (preserves_vertical a b z).mp

theorem simple_invariant (a : preserves P (diagField n)) (b : preserves Q (diagField n))
    {T : Submodule ℂ (Changes P Q)} (h : ∀ x ∈ T, linField a b x ∈ T) :
    Function.Bijective ((linField a b).restrict h) := by
  have e : Function.Injective ((linField a b).restrict h) :=
    fun _ _ q => Subtype.ext (lin_inj a b (congrArg Subtype.val q))
  exact ⟨e,LinearMap.injective_iff_surjective.mp e⟩

end SP03.Series.Flags
end
