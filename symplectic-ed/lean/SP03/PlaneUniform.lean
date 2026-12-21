module
public import SP03.PlaneCurve

/-! Cauchy bounds for all conjugate central coordinates from one integral series fiber. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

open Polynomial Filter Topology
open scoped NNReal
attribute [local instance 2000] HahnSeries.instAlgebra

variable {P : Curve m} {φ : DataField m →+* ℂ} {r : ℕ}

def IntegralFiber (f : F ≃+* ℂ) (P : Curve m) (r : ℕ) :=
  ∀ z : Centre (image f P) r, low 0 (f.symm.mapMatrix z.val)

theorem product_integral {n : ℕ} (e : Fin n ≃ Centre (image f P) r)
    (s : IntegralFiber f P r) (i : Entry m)
    {p : Polynomial (DataField m)} (h : p.map φ=valueProduct (fun k => flat (e k).val i))
    (j : ℕ) : f.symm (φ (p.coeff j))∈integral := by
  have t (k : Fin n) : f.symm (flat (e k).val i)∈integral := by
    apply (band_iff (k:=0)).mpr
    intro q w
    rw [Int.cast_zero] at w
    exact s (e k) i.1 i.2 q w
  let v (k : Fin n) : integral := ⟨_,t k⟩
  have w : (p.map φ).map f.symm.toRingHom=(∏ k,(X-C (v k))).map integral.subtype := by
    rw [h,product_change]
    simp only [Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]
    rfl
  change f.symm.toRingHom (φ (p.coeff j))∈integral
  rw [← Polynomial.coeff_map φ,← Polynomial.coeff_map,w,Polynomial.coeff_map]
  exact ((∏ k,(X-C (v k))).coeff j).property

theorem uniform_poly (g : ∀ i, φ (dataVar m i)=flat (image f P) i)
    {p : Polynomial (DataField m)} (k : ∀ j, f.symm (φ (p.coeff j))∈integral) :
    ∃ M : ℝ≥0, ∀ᶠ t in 𝓝 (0:ℂ), ∀ ψ : DataField m →+* ℂ,
      (∀ i, ψ (dataVar m i)=spec P t i) → (p.map ψ).Monic → (p.map ψ).cauchyBound ≤ M := by
  choose B h using fun j => rational_bound g (k j)
  refine ⟨(Finset.range p.natDegree).sup B + 1,?_⟩
  filter_upwards [(eventually_all_finset (Finset.range p.natDegree)).mpr fun i _ => h i]
    with t l ψ e w
  rw [cauchyBound,w.leadingCoeff,nnNorm_one,div_one,natDegree_map]
  apply add_le_add_left
  exact Finset.sup_le fun i j => by
    rw [Polynomial.coeff_map]
    exact (l i j ψ e).trans (Finset.le_sup j)

theorem uniform_entry (a : AlgebraicIndependent ℚ (spec P 1))
    (s : IntegralFiber f P r) (i : Entry m) :
    ∃ M : ℝ≥0, ∀ᶠ t in 𝓝 (0:ℂ), AlgebraicIndependent ℚ (spec P t) →
      ∀ z : Centre (matrixOf (spec P t)) r, ‖flat z.val i‖₊≤M := by
  have A := independent_image f a
  obtain ⟨φ,g⟩ := embed_data A
  let := φ.toAlgebra
  have k : (algebraMap (DataField m) ℂ).mapMatrix (genericMatrix m)=image f P :=
    Matrix.ext fun j l => g (j,l)
  obtain ⟨e⟩ := centre_spec A r
  obtain ⟨p,h⟩ := entry_product A _ k e.symm i.1 i.2
  change p.map φ=valueProduct (fun j => flat (e.symm j).val i) at h
  have b : (p.map φ).Monic := by rw [h]; exact monic_prod_X_sub_C _ _
  obtain ⟨M,w⟩ := uniform_poly g (product_integral e.symm s i h)
  refine ⟨M,w.mono fun t l at' z => ?_⟩
  obtain ⟨u,v⟩ := conjugate A at'
  have c : ∀ j, u (flat (image f P) j)=flat (matrixOf (spec P t)) j := v
  obtain ⟨Z,j,d,y⟩ := move_back u c z.property.1
  obtain ⟨o,ho⟩ := e.symm.surjective ⟨_,j,d.trans z.property.2⟩
  have root : (p.map φ).IsRoot (flat Z i) := by
    rw [h,← show flat (e.symm o).val i=flat Z i by rw [ho]]
    exact valueProduct_root _ o
  let ψ := u.toRingHom.comp φ
  have b' : (p.map ψ).Monic := by rw [← Polynomial.map_map]; exact b.map _
  have x : (p.map ψ).IsRoot (flat z.val i) := by
    rw [← Polynomial.map_map,← y]
    exact root.map _
  exact (x.norm_lt_cauchyBound b'.ne_zero).le.trans
    (l ψ (fun j => by rw [RingHom.comp_apply,g]; exact v j) b')

end Pole

end SP03.Series.Gauge.Plane
end

