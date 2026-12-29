module
public import FR11.HopfBlocks

/-!
# Three arbitrary quaternionic rows

An invertible quaternionic change of coordinates reduces three distinct
quaternionic projective rows to the two coordinates and their sum. We
remove the distinctness hypothesis by compactness.
-/

@[expose] public section
noncomputable section
open scoped Quaternion
namespace FR11.Hopf

abbrev Row := Space →ₗ[ℝ] V

/-- The row is linear over the quaternions acting on the right. -/
def Right (A : Row) : Prop := ∀ x z, A (x.1*z, x.2*z) = A x*z

def Collide (u v w : V) (A B C : Row) (h : Space →ₗ[ℝ] ℝ) (E F : Extra) : Prop :=
  ∃ x y : Space, x ≠ 0 ∧ y ≠ 0 ∧ h x = 0 ∧ h y = 0 ∧
    cross u (A x) (A y) = 0 ∧ cross v (B x) (B y) = 0 ∧
    cross w (C x) (C y) = 0 ∧ E x y = 0 ∧ F x y = 0

variable {u v w p : V} {A B C : Row}

theorem Axis.conj (hu : Axis u) (hp : p ≠ 0) : Axis (p⁻¹*u*p) where
  sq := by
    rw [mul_assoc, ← mul_assoc p, ← mul_assoc p, mul_inv_cancel₀ hp,
      one_mul, ← mul_assoc, mul_assoc p⁻¹ u u, hu.sq, mul_neg_one, neg_mul, inv_mul_cancel₀ hp]
  imag := by
    rw [Quaternion.inv_def]
    simp [star_mul, hu.imag, mul_assoc]

theorem cross_conj {z z' : V} (hp : p ≠ 0) (he : cross (p⁻¹*u*p) z z' = 0) :
    cross u (p*z) (p*z') = 0 := by
  rw [Quaternion.inv_def] at he
  apply (smul_eq_zero.mp (show (Quaternion.normSq p)⁻¹ • cross u (p*z) (p*z') = 0 from ?_)).resolve_left
    (inv_ne_zero (Quaternion.normSq_ne_zero.mpr hp))
  simpa only [cross, star_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add] using he

namespace Reduction

def line (x : Space) (p : V) : V →ₗ[ℝ] Space :=
  ((LinearMap.mulLeft ℝ (x.1*p)).prod (LinearMap.mulLeft ℝ (x.2*p)))

def lift (C : Row) (x y : Space) : Space →ₗ[ℝ] Space :=
  (line x (C x)⁻¹).comp (LinearMap.fst ℝ V V) + (line y (C y)⁻¹).comp (LinearMap.snd ℝ V V)

theorem line_apply (ha : Right A) (x : Space) (p z : V) : A (line x p z) = A x*(p*z) := by
  change A ((x.1*p)*z, (x.2*p)*z) = _
  rw [mul_assoc, mul_assoc, ha]

theorem lift_apply (ha : Right A) (C : Row) (x y z : Space) :
    A (lift C x y z) = A x*((C x)⁻¹*z.1) + A y*((C y)⁻¹*z.2) := by
  change A (line x (C x)⁻¹ z.1 + line y (C y)⁻¹ z.2) = _
  rw [map_add, line_apply ha, line_apply ha]

theorem collide_attr (ha : Right A) (hb : Right B) (hc : Right C)
    (h₁ : Function.Injective (A.prod B)) (h₂ : Function.Injective (A.prod C))
    (h₃ : Function.Injective (B.prod C))
    (hu : Axis u) (hv : Axis v) (hw : Axis w)
    (h : Space →ₗ[ℝ] ℝ) (E F : Extra)
    (he : ∀ x y, E x y = E y x) (hf : ∀ x y, F x y = F y x) :
    Collide u v w A B C h E F := by
  have hsur := LinearMap.injective_iff_surjective.mp h₁
  obtain ⟨x, hx⟩ := hsur (1,0)
  obtain ⟨y, hy⟩ := hsur (0,1)
  have hax : A x = 1 := congrArg Prod.fst hx
  have hay : A y = 0 := congrArg Prod.fst hy
  have hbx : B x = 0 := congrArg Prod.snd hx
  have hby : B y = 1 := congrArg Prod.snd hy
  have hcx : C x ≠ 0 := by
    intro h'
    have hx0 : x = 0 := h₃ (by rw [map_zero]; exact Prod.ext hbx h')
    exact one_ne_zero (hax.symm.trans (by rw [hx0,map_zero]))
  have hcy : C y ≠ 0 := by
    intro h'
    have hy0 : y = 0 := h₂ (by rw [map_zero]; exact Prod.ext hay h')
    exact one_ne_zero (hby.symm.trans (by rw [hy0,map_zero]))
  let D := lift C x y
  have hA (z : Space) : A (D z) = (C x)⁻¹*z.1 := by simp [D, lift_apply ha, hax,hay]
  have hB (z : Space) : B (D z) = (C y)⁻¹*z.2 := by simp [D, lift_apply hb, hbx,hby]
  have hC (z : Space) : C (D z) = z.1 + z.2 := by
    rw [show D = _ from rfl, lift_apply hc, mul_inv_cancel_left₀ hcx, mul_inv_cancel_left₀ hcy]
  have hD (z : Space) (hz : z ≠ 0) : D z ≠ 0 := by
    intro hd
    apply hz
    exact Prod.ext
      ((mul_eq_zero.mp ((hA z).symm.trans (by rw [hd,map_zero]))).resolve_left (inv_ne_zero hcx))
      ((mul_eq_zero.mp ((hB z).symm.trans (by rw [hd,map_zero]))).resolve_left (inv_ne_zero hcy))
  obtain ⟨z,z',hz,hz',h0,h0',ha',hb',hc',he',hf'⟩ := three_blocks_collision
    (hu.conj (inv_ne_zero hcx)) (hv.conj (inv_ne_zero hcy)) hw
    (h.comp D) (E.compl₁₂ D D) (F.compl₁₂ D D) (fun a b => he (D a) (D b))
    (fun a b => hf (D a) (D b))
  refine ⟨D z,D z',hD z hz,hD z' hz',h0,h0',?_,?_,?_,he',hf'⟩
  · rw [hA,hA]
    exact cross_conj (inv_ne_zero hcx) ha'
  · rw [hB,hB]
    exact cross_conj (inv_ne_zero hcy) hb'
  · rw [hC,hC]
    exact hc'

end Reduction

namespace Perturbation

def pencil (A P : Row) (t : ℝ) := A - t • P

theorem right_pencil {P : Row} (ha : Right A) (hp : Right P) (t : ℝ) : Right (pencil A P t) := by
  intro x z
  simp only [pencil, LinearMap.sub_apply, LinearMap.smul_apply, ha x z, hp x z,
    sub_mul, smul_mul_assoc]

theorem pencil_cont (A P : Row) : Continuous (fun p : ℝ × Space => pencil A P p.1 p.2) :=
  (A.continuous_of_finiteDimensional.comp continuous_snd).sub
    (continuous_fst.smul (P.continuous_of_finiteDimensional.comp continuous_snd))

def bad (A B P Q : Row) := {t | ¬Function.Injective ((pencil A P t).prod (pencil B Q t))}

theorem bad_finite (A B : Row) {P Q : Row} (hp : Function.Injective (P.prod Q)) :
    (bad A B P Q).Finite := by
  let L := LinearEquiv.ofBijective (P.prod Q)
    ⟨hp, LinearMap.injective_iff_surjective.mp hp⟩
  let M := L.symm.toLinearMap.comp (A.prod B)
  apply (Module.End.finite_hasEigenvalue M).subset
  intro t h
  change ¬Function.Injective ((pencil A P t).prod (pencil B Q t)) at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at h
  push Not at h
  obtain ⟨x,hx,hne⟩ := h
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne⟩
  change L.symm (A.prod B x) = t • x
  apply L.injective
  rw [L.apply_symm_apply, map_smul]
  apply Prod.ext
  · exact sub_eq_zero.mp (congrArg Prod.fst hx)
  · exact sub_eq_zero.mp (congrArg Prod.snd hx)

abbrev S := Metric.sphere (0 : Space) 1

theorem ne (x : S) : x.val ≠ 0 := norm_ne_zero_iff.mp (by simp)

def normed (x : Space) (h : x ≠ 0) : S :=
  ⟨‖x‖⁻¹ • x, by simpa using (norm_smul_inv_norm (𝕜 := ℝ) h)⟩

theorem cross_smul (u x y : V) (t s : ℝ) :
    cross u (t • x) (s • y) = (t*s) • cross u x y := by
  simp only [cross,Quaternion.star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,
    mul_comm s t]

theorem closed_collide (u v w : V) (A B C P Q R : Row)
    (h : Space →ₗ[ℝ] ℝ) (E F : Extra) :
    IsClosed {t | Collide u v w (pencil A P t) (pencil B Q t) (pencil C R t) h E F} := by
  let r := fun t (z : S × S) => h z.1.val = 0 ∧ h z.2.val = 0 ∧
    cross u (pencil A P t z.1.val) (pencil A P t z.2.val) = 0 ∧
    cross v (pencil B Q t z.1.val) (pencil B Q t z.2.val) = 0 ∧
    cross w (pencil C R t z.1.val) (pencil C R t z.2.val) = 0 ∧
    E z.1.val z.2.val = 0 ∧ F z.1.val z.2.val = 0
  have he : {t | Collide u v w (pencil A P t) (pencil B Q t) (pencil C R t) h E F} =
      {t | ∃ z, r t z} := by
    ext t
    constructor
    · rintro ⟨x,y,hx,hy,h1,h2,h3,h4,h5,h6,h7⟩
      refine ⟨(normed x hx,normed y hy),?_⟩
      simp only [r,normed,map_smul,LinearMap.smul_apply,cross_smul,h1,h2,h3,h4,h5,h6,h7,
        smul_zero,and_self]
    · rintro ⟨⟨x,y⟩,hz⟩
      exact ⟨x,y,ne x,ne y,hz⟩
  rw [he]
  apply System.closed_project r
  let X := ℝ × S × S
  have ht : Continuous (fun p : X => p.1) := continuous_fst
  have hx : Continuous (fun p : X => p.2.1.val) := by fun_prop
  have hy : Continuous (fun p : X => p.2.2.val) := by fun_prop
  have hc (u : V) (A P : Row) :
      Continuous (fun p : X => cross u (pencil A P p.1 p.2.1.val) (pencil A P p.1 p.2.2.val)) := by
    have h₁ := (pencil_cont A P).comp (ht.prodMk hx)
    have h₂ := (pencil_cont A P).comp (ht.prodMk hy)
    exact ((h₁.star.mul continuous_const).mul h₂).add ((h₂.star.mul continuous_const).mul h₁)
  have hd (E : Extra) : Continuous (fun p : X => E p.2.1.val p.2.2.val) :=
    (E.toContinuousBilinearMap.continuous.comp hx).clm_apply hy
  have hh := h.continuous_of_finiteDimensional
  exact (isClosed_eq (hh.comp hx) continuous_const).inter
    ((isClosed_eq (hh.comp hy) continuous_const).inter
      ((isClosed_eq (hc u A P) continuous_const).inter
        ((isClosed_eq (hc v B Q) continuous_const).inter
          ((isClosed_eq (hc w C R) continuous_const).inter
            ((isClosed_eq (hd E) continuous_const).inter (isClosed_eq (hd F) continuous_const))))))

theorem collide_all (ha : Right A) (hb : Right B) (hc : Right C)
    (hu : Axis u) (hv : Axis v) (hw : Axis w)
    (h : Space →ₗ[ℝ] ℝ) (E F : Extra)
    (he : ∀ x y, E x y = E y x) (hf : ∀ x y, F x y = F y x) :
    Collide u v w A B C h E F := by
  let P := LinearMap.fst ℝ V V
  let Q := LinearMap.snd ℝ V V
  let R := P + Q
  have hp : Right P := fun _ _ => rfl
  have hq : Right Q := fun _ _ => rfl
  have hr : Right R := fun x z => (add_mul x.1 x.2 z).symm
  have hpq : Function.Injective (P.prod Q) := fun _ _ h' => h'
  have hpr : Function.Injective (P.prod R) := by
    intro x y h'
    have h₁ : x.1 = y.1 := by have hh := congrArg Prod.fst h'; exact hh
    have h₂ : x.1+x.2 = y.1+y.2 := congrArg Prod.snd h'
    rw [h₁] at h₂
    exact Prod.ext h₁ (add_left_cancel h₂)
  have hqr : Function.Injective (Q.prod R) := by
    intro x y h'
    have h₁ : x.2 = y.2 := congrArg Prod.fst h'
    have h₂ : x.1+x.2 = y.1+y.2 := congrArg Prod.snd h'
    rw [h₁] at h₂
    exact Prod.ext (add_right_cancel h₂) h₁
  let D := {t | Collide u v w (pencil A P t) (pencil B Q t) (pencil C R t) h E F}
  have hd : IsClosed D := closed_collide _ _ _ _ _ _ _ _ _ _ _ _
  have hfin : Dᶜ.Finite := by
    apply ((bad_finite A B hpq).union
      ((bad_finite A C hpr).union (bad_finite B C hqr))).subset
    intro t h'
    by_contra hn
    simp only [Set.mem_union,bad,Set.mem_ofPred_eq,not_or,not_not] at hn
    exact h' (Reduction.collide_attr (right_pencil ha hp t) (right_pencil hb hq t)
      (right_pencil hc hr t) hn.1 hn.2.1 hn.2.2 hu hv hw h E F he hf)
  have hcl : IsClopen D := ⟨hd, isClosed_compl_iff.mp hfin.isClosed⟩
  have hne : D.Nonempty := by simpa using hfin.infinite_compl.nonempty
  have hzero : (0 : ℝ) ∈ D := by rw [hcl.eq_univ hne]; exact Set.mem_univ _
  simpa [D,pencil] using hzero

end Perturbation

/-- Even after arbitrary right-quaternionic changes of coordinates in each
Hopf block, any two additional symmetric measurements fail on every real
hyperplane, including the case of coincident or zero quaternionic rows. -/
theorem three_rows_fail (ha : Right A) (hb : Right B) (hc : Right C)
    (hu : Axis u) (hv : Axis v) (hw : Axis w)
    (h : Space →ₗ[ℝ] ℝ) (E F : Extra)
    (he : ∀ x y, E x y = E y x) (hf : ∀ x y, F x y = F y x) :
    ∃ x y : Space, h x = 0 ∧ h y = 0 ∧ y ≠ x ∧ y ≠ -x ∧
      block u (A x) = block u (A y) ∧ block v (B x) = block v (B y) ∧
      block w (C x) = block w (C y) ∧ E x x = E y y ∧ F x x = F y y := by
  obtain ⟨x,y,hx,hy,h1,h2,h3,h4,h5,h6,h7⟩ :=
    Perturbation.collide_all ha hb hc hu hv hw h E F he hf
  refine ⟨x+y, x-y, by simp [h1,h2], by simp [h1,h2], ?_, ?_, ?_, ?_, ?_,
    extra_eq he h6, extra_eq hf h7⟩
  · intro h'
    apply hy
    have hh : (2 : ℝ) • y = 0 := by
      rw [two_smul, show y+y = (x+y)-(x-y) from by abel, h', sub_self]
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  · intro h'
    apply hx
    have hh : (2 : ℝ) • x = 0 := by
      rw [two_smul, show x + x = (x-y)+(x+y) from by abel, h', neg_add_cancel]
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  · rw [map_add,map_sub,block_eq h3]
  · rw [map_add,map_sub,block_eq h4]
  · rw [map_add,map_sub,block_eq h5]

#print axioms Perturbation.collide_all
#print axioms three_rows_fail

end FR11.Hopf
