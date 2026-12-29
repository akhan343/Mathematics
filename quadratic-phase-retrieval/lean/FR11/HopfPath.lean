module
public import FR11.HopfPlane

/-!
# Orientation reversal for a family of four-variable systems

A split pair of restricted binary forms remains split until a common zero
appears. On this component the Jacobian orientation is well defined. Reversing
exactly three rows at the end of the path forces a common zero.
-/

@[expose] public section
noncomputable section
open scoped Quaternion
open Matrix Module
namespace FR11.Hopf

abbrev Sphere := Metric.sphere (0 : V) 1

theorem sphere_ne (x : Sphere) : (x : V) ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

def unit (x : V) (h : x ≠ 0) : Sphere :=
  ⟨‖x‖⁻¹ • x, by simpa using (norm_smul_inv_norm (𝕜 := ℝ) h)⟩

structure System where
  c : ℝ → V →ₗ[ℝ] ℝ
  d : ℝ → V →ₗ[ℝ] ℝ
  F : ℝ → Pair
  cc : Continuous (fun p : ℝ × V => c p.1 p.2)
  cd : Continuous (fun p : ℝ × V => d p.1 p.2)
  ca : Continuous (fun p : ℝ × V × V => (F p.1).a p.2.1 p.2.2)
  cb : Continuous (fun p : ℝ × V × V => (F p.1).b p.2.1 p.2.2)
  c1 : ∀ x, c 1 x = c 0 x
  d1 : ∀ x, d 1 x = -d 0 x
  a1 : ∀ x y, (F 1).a x y = -(F 0).a x y
  b1 : ∀ x y, (F 1).b x y = -(F 0).b x y

namespace System
variable (S : System)

def K (t : ℝ) := LinearMap.ker ((S.c t).prod (S.d t))

theorem mem (t : ℝ) (x : V) : x ∈ S.K t ↔ S.c t x = 0 ∧ S.d t x = 0 := by
  rw [K, LinearMap.mem_ker, Prod.ext_iff]
  rfl

theorem dim (t : ℝ) : 1 < finrank ℝ (S.K t) := by
  have h := LinearMap.finrank_range_add_finrank_ker ((S.c t).prod (S.d t))
  have he : finrank ℝ V = 4 := Quaternion.finrank_eq_four
  have h'' := Submodule.finrank_le (LinearMap.range ((S.c t).prod (S.d t)))
  rw [finrank_prod, Module.finrank_self] at h''
  unfold K
  omega

theorem exists_ne (t : ℝ) : ∃ x ∈ S.K t, x ≠ 0 := by
  apply (S.K t).ne_bot_iff.mp
  intro he
  have h := S.dim t
  rw [he] at h
  simp at h

def differential (t : ℝ) (x : V) : V →ₗ[ℝ] Fin 4 → ℝ :=
  LinearMap.pi ![S.c t, S.d t, (S.F t).a x, (S.F t).b x]

theorem injective {t : ℝ} (h : (S.F t).Full (S.K t)) {x : V}
    (hx : x ∈ S.K t) (hn : x ≠ 0) : Function.Injective (S.differential t x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have h0 : S.c t y = 0 := congrFun hy 0
  have h1 : S.d t y = 0 := congrFun hy 1
  exact (h x hx y ((S.mem t y).mpr ⟨h0, h1⟩) (congrFun hy 2) (congrFun hy 3)).resolve_left hn

theorem full_iff_split {t : ℝ} (hr : (S.F t).Regular (S.K t)) :
    (S.F t).Full (S.K t) ↔ (S.F t).Split (S.K t) := by
  refine ⟨fun h => ?_, fun h => h.full hr⟩
  obtain ⟨x, hx, hn⟩ := S.exists_ne t
  have he : finrank ℝ V = finrank ℝ (Fin 4 → ℝ) := by
    rw [Quaternion.finrank_eq_four, finrank_pi, Fintype.card_fin]
  have hu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
    (S.injective h hx hn)
  apply h.split_of_surj hx hn
  intro a b
  obtain ⟨y, hy⟩ := hu ![0, 0, a, b]
  exact ⟨y, (S.mem t y).mpr ⟨congrFun hy 0, congrFun hy 1⟩, congrFun hy 2, congrFun hy 3⟩

theorem closed_project {X : Type} [TopologicalSpace X] [CompactSpace X]
    (r : ℝ → X → Prop) (h : IsClosed {p : ℝ × X | r p.1 p.2}) :
    IsClosed {t | ∃ x, r t x} := by
  have he : {t | ∃ x, r t x} = Prod.fst '' {p : ℝ × X | r p.1 p.2} := by
    ext t
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(t,x), hx, rfl⟩
    · rintro ⟨⟨s,x⟩, hx, rfl⟩
      exact ⟨x, hx⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ h

private theorem closed_mem {X : Type} [TopologicalSpace X] {t : X → ℝ} {z : X → V}
    (ht : Continuous t) (hz : Continuous z) : IsClosed {p | z p ∈ S.K (t p)} := by
  simp_rw [S.mem]
  exact (isClosed_eq (S.cc.comp (ht.prodMk hz)) continuous_const).inter
    (isClosed_eq (S.cd.comp (ht.prodMk hz)) continuous_const)

private theorem closed_split (hr : ∀ t, (S.F t).Regular (S.K t)) :
    IsClosed {t | (S.F t).Split (S.K t)} := by
  let r := fun (t : ℝ) (z : Sphere × Sphere) =>
    z.1.val ∈ S.K t ∧ z.2.val ∈ S.K t ∧
    (S.F t).a z.1.val z.1.val = 0 ∧ (S.F t).a z.2.val z.2.val = 0 ∧
    0 ≤ (S.F t).b z.1.val z.1.val ∧ (S.F t).b z.2.val z.2.val ≤ 0
  have he : {t | (S.F t).Split (S.K t)} = {t | ∃ z, r t z} := by
    ext t
    constructor
    · rintro ⟨x, hx, y, hy, ax, ay, bx, byy⟩
      have hx0 : x ≠ 0 := by rintro rfl; simp at bx
      have hy0 : y ≠ 0 := by rintro rfl; simp at byy
      refine ⟨(unit x hx0, unit y hy0), (S.K t).smul_mem _ hx, (S.K t).smul_mem _ hy,
        ?_, ?_, ?_, ?_⟩
      all_goals simp only [unit, map_smul, LinearMap.smul_apply, smul_eq_mul, ax, ay, mul_zero]
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) bx.le)
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) byy.le)
    · rintro ⟨⟨x,y⟩, hx, hy, ax, ay, bx, byy⟩
      exact ⟨x, hx, y, hy, ax, ay, lt_of_le_of_ne bx
        (fun h => sphere_ne x (hr t _ hx ax h.symm)),
        lt_of_le_of_ne byy (fun h => sphere_ne y (hr t _ hy ay h))⟩
  rw [he]
  apply closed_project r
  let X := ℝ × Sphere × Sphere
  have ht : Continuous (fun p : X => p.1) := continuous_fst
  have hx : Continuous (fun p : X => p.2.1.val) := by fun_prop
  have hy : Continuous (fun p : X => p.2.2.val) := by fun_prop
  exact (S.closed_mem ht hx).inter ((S.closed_mem ht hy).inter
    ((isClosed_eq (S.ca.comp (ht.prodMk (hx.prodMk hx))) continuous_const).inter
      ((isClosed_eq (S.ca.comp (ht.prodMk (hy.prodMk hy))) continuous_const).inter
        ((isClosed_le continuous_const (S.cb.comp (ht.prodMk (hx.prodMk hx)))).inter
          (isClosed_le (S.cb.comp (ht.prodMk (hy.prodMk hy))) continuous_const)))))

private theorem open_full : IsOpen {t | (S.F t).Full (S.K t)} := by
  let r := fun (t : ℝ) (z : Sphere × Sphere) =>
    z.1.val ∈ S.K t ∧ z.2.val ∈ S.K t ∧
    (S.F t).a z.1.val z.2.val = 0 ∧ (S.F t).b z.1.val z.2.val = 0
  have he : {t | (S.F t).Full (S.K t)} = {t | ∃ z, r t z}ᶜ := by
    ext t
    constructor
    · intro h
      rintro ⟨⟨x,y⟩, hx, hy, ha, hb⟩
      exact sphere_ne y ((h x hx y hy ha hb).resolve_left (sphere_ne x))
    · intro h x hx y hy ha hb
      by_contra! hn
      refine h ⟨(unit x hn.1, unit y hn.2), (S.K t).smul_mem _ hx, (S.K t).smul_mem _ hy,
        ?_, ?_⟩
      all_goals simp only [unit, map_smul, LinearMap.smul_apply, smul_eq_mul, ha, hb, mul_zero]
  rw [he]
  refine @IsClosed.isOpen_compl _ _ _ ?_
  apply closed_project r
  let X := ℝ × Sphere × Sphere
  have ht : Continuous (fun p : X => p.1) := continuous_fst
  have hx : Continuous (fun p : X => p.2.1.val) := by fun_prop
  have hy : Continuous (fun p : X => p.2.2.val) := by fun_prop
  exact (S.closed_mem ht hx).inter ((S.closed_mem ht hy).inter
    ((isClosed_eq (S.ca.comp (ht.prodMk (hx.prodMk hy))) continuous_const).inter
      (isClosed_eq (S.cb.comp (ht.prodMk (hx.prodMk hy))) continuous_const)))

theorem full_all (hr : ∀ t, (S.F t).Regular (S.K t)) (hs : (S.F 0).Split (S.K 0)) :
    ∀ t, (S.F t).Full (S.K t) := by
  have he : {t | (S.F t).Full (S.K t)} = {t | (S.F t).Split (S.K t)} :=
    Set.ext fun t => S.full_iff_split (hr t)
  have hc : IsClopen {t | (S.F t).Full (S.K t)} :=
    ⟨he.symm ▸ S.closed_split hr, S.open_full⟩
  have hU := hc.eq_univ ⟨0, hs.full (hr 0)⟩
  intro t
  change t ∈ {t | (S.F t).Full (S.K t)}
  rw [hU]
  exact Set.mem_univ _

def coord : V ≃ₗ[ℝ] Fin 4 → ℝ := QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)

def jac (t : ℝ) (x : V) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' ((S.differential t x).comp coord.symm.toLinearMap)

theorem jac_ne {t : ℝ} (h : (S.F t).Full (S.K t)) {x : V}
    (hx : x ∈ S.K t) (hn : x ≠ 0) : (S.jac t x).det ≠ 0 := by
  have hi : Function.Injective (S.jac t x).mulVec := by
    intro v w he
    rw [jac, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at he
    exact coord.symm.injective (S.injective h hx hn he)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero

theorem jac_cont : Continuous (fun p : ℝ × V => (S.jac p.1 p.2).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  let z := coord.symm (Pi.single j 1)
  fin_cases i
  · exact S.cc.comp (continuous_fst.prodMk (continuous_const (y := z)))
  · exact S.cd.comp (continuous_fst.prodMk (continuous_const (y := z)))
  · exact S.ca.comp (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := z))))
  · exact S.cb.comp (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := z))))

theorem jac_flip (x : V) : (S.jac 1 x).det = -(S.jac 0 x).det := by
  let D : Fin 4 → ℝ := ![1,-1,-1,-1]
  have he : S.jac 1 x = diagonal D * S.jac 0 x := by
    ext i j
    rw [diagonal_mul]
    let y := coord.symm (Pi.single j 1)
    fin_cases i
    · change S.c 1 y = 1 * S.c 0 y
      rw [one_mul, S.c1]
    · change S.d 1 y = -1 * S.d 0 y
      rw [neg_one_mul, S.d1]
    · change (S.F 1).a x y = -1 * (S.F 0).a x y
      rw [neg_one_mul, S.a1]
    · change (S.F 1).b x y = -1 * (S.F 0).b x y
      rw [neg_one_mul, S.b1]
  rw [he, det_mul, det_diagonal]
  simp [D, Fin.prod_univ_succ]

private theorem no_opposite {t : ℝ} (h : (S.F t).Full (S.K t))
    (x y : Sphere) (hx : x.val ∈ S.K t) (hy : y.val ∈ S.K t)
    (hp : 0 ≤ (S.jac t x.val).det) (hn : (S.jac t y.val).det ≤ 0) : False := by
  let D : S.K t → ℝ := fun z => (S.jac t z.val).det
  have hpair : Continuous (fun z : S.K t => (t,z.val)) := by fun_prop
  have hc := S.jac_cont.comp hpair
  change Continuous D at hc
  have hu := isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (S.dim t)) (0 : S.K t) 1
  have hx' : (⟨x.val,hx⟩ : S.K t) ∈ Metric.sphere (0 : S.K t) 1 := by
    simp
  have hy' : (⟨y.val,hy⟩ : S.K t) ∈ Metric.sphere (0 : S.K t) 1 := by
    simp
  obtain ⟨z, hz, he⟩ := hu.intermediate_value hy' hx' hc.continuousOn
    (show (0 : ℝ) ∈ _ from ⟨hn, hp⟩)
  refine S.jac_ne h z.property ?_ he
  intro he'
  have hz' : z = 0 := Subtype.ext he'
  simp [hz'] at hz

/-- A half-twisted family has a nontrivial simultaneous zero whenever its
initial pair splits. No constant-rank hypothesis on the linear rows is needed. -/
theorem impossible (hr : ∀ t, (S.F t).Regular (S.K t))
    (hs : (S.F 0).Split (S.K 0)) : False := by
  have hf := S.full_all hr hs
  let P := {t | ∃ x : Sphere, x.val ∈ S.K t ∧ 0 ≤ (S.jac t x.val).det}
  let N := {t | ∃ x : Sphere, x.val ∈ S.K t ∧ (S.jac t x.val).det ≤ 0}
  have ht : Continuous (fun p : ℝ × Sphere => p.1) := continuous_fst
  have hx : Continuous (fun p : ℝ × Sphere => p.2.val) := by fun_prop
  have hj := S.jac_cont.comp (ht.prodMk hx)
  have hp : IsClosed P := closed_project
    (fun t (x : Sphere) => x.val ∈ S.K t ∧ 0 ≤ (S.jac t x.val).det)
    ((S.closed_mem ht hx).inter (isClosed_le continuous_const hj))
  have hn : IsClosed N := closed_project
    (fun t (x : Sphere) => x.val ∈ S.K t ∧ (S.jac t x.val).det ≤ 0)
    ((S.closed_mem ht hx).inter (isClosed_le hj continuous_const))
  have hd : Pᶜ = N := by
    ext t
    constructor
    · intro h
      obtain ⟨z, hz, hz'⟩ := S.exists_ne t
      have hmem : (unit z hz').val ∈ S.K t := (S.K t).smul_mem _ hz
      exact ⟨unit z hz', hmem, le_of_not_ge (fun he => h ⟨unit z hz', hmem, he⟩)⟩
    · rintro ⟨y, hy, hn'⟩ ⟨x, hx', hp'⟩
      exact S.no_opposite (hf t) x y hx' hy hp' hn'
  have hcl : IsClopen P := ⟨hp, isClosed_compl_iff.mp (hd.symm ▸ hn)⟩
  obtain ⟨z, hz, hz'⟩ := S.exists_ne 0
  let x := unit z hz'
  have h0 : x.val ∈ S.K 0 := (S.K 0).smul_mem _ hz
  have h1 : x.val ∈ S.K 1 := by simpa [S.mem, S.c1, S.d1] using h0
  have flip := S.jac_flip x.val
  have hp' : P.Nonempty := by
    rcases le_total 0 (S.jac 0 x.val).det with h | h
    · exact ⟨0, x, h0, h⟩
    · exact ⟨1, x, h1, by linarith⟩
  have hn' : N.Nonempty := by
    rcases le_total 0 (S.jac 0 x.val).det with h | h
    · exact ⟨1, x, h1, by linarith⟩
    · exact ⟨0, x, h0, h⟩
  rw [← hd, hcl.eq_univ hp', Set.compl_univ] at hn'
  exact Set.not_nonempty_empty hn'

end System

#print axioms System.impossible

end FR11.Hopf
