module
public import SP03.SymmetricCutBorder

/-! Antisymmetrizing polynomials and relations before the rank test. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open Module MvPolynomial Window
variable {x : Params} {n : ℕ}

abbrev Pol4 := PrimeFiber.Pol 4 ℂ
def T : Pol4 →ₐ[ℂ] Pol4 := aeval fun i : Entry 4 => (X (i.2,i.1) : Pol4)
def B : Pol4 →ₐ[ℂ] Pol4 :=
  aeval fun i : Entry 4 => (C (eps i.1) * X i * C (eps i.2) : Pol4)

theorem T_cls (p : Pol4) : Q x (T p) = tau x (Q x p) := by
  have e : (Q x).comp T = (tau x).comp (Q x) := by
    ext i : 1
    rw [AlgHom.comp_apply,T,aeval_X,AlgHom.comp_apply]
    exact (tau_coord i.1 i.2).symm
  exact DFunLike.congr_fun e p

theorem B_cls (p : Pol4) : Q x (B p) = mu x (Q x p) := by
  have e : (Q x).comp B = (mu x).comp (Q x) := by
    ext i : 1
    rw [AlgHom.comp_apply,B,aeval_X,AlgHom.comp_apply,map_mul,map_mul]
    exact (mu_coord i.1 i.2).symm
  exact DFunLike.congr_fun e p

def project (x : Params) : Pol4 →ₗ[ℂ] Pol4 :=
  (LinearMap.id - B.toLinearMap).comp ((LinearMap.id - T.toLinearMap).comp (sign x).delta)

def anti (x : Params) (y : A x) :=
  let u := y - sigma x y
  let v := u - tau x u
  v - mu x v

theorem project_cls (p : Pol4) : Q x (project x p) = anti x (Q x p) := by
  let q := (sign x).delta p
  change Q x ((q - T q) - B (q - T q)) = _
  rw [map_sub,B_cls,map_sub,T_cls]
  have t : Q x q = Q x p - sigma x (Q x p) := map_sub (Q x) _ _
  rw [t]
  rfl

theorem anti_mul {y : A x} (h : y ∈ joint x) : anti x y = (8:ℂ) • y := by
  obtain ⟨u,v⟩ := negative_mem.mp h
  obtain ⟨w,t⟩ := negative_mem.mp u
  simp only [anti,map_sub,odd_iff.mp w,t,v,map_neg]
  rw [show (8:ℂ)=2*2*2 by norm_num,mul_smul,mul_smul]
  simp only [two_smul]
  abel

theorem projected_in {p : Pol4} (k : p ∈ words (Entry 4) ℂ n) :
    Q x (project x p) ∈ jointAt x n := by
  let u := Q x ((sign x).delta p)
  have h : u ∈ oddAt x n := word_in ((sign x).delta_in k)
  let v := u - tau x u
  have r : v ∈ bothAt x n := by
    refine ⟨Submodule.sub_mem _ h.1 (tau_through h.1),negative_mem.mpr
      ⟨Submodule.sub_mem _ h.2 (odd_tau h.2),?_⟩⟩
    rw [show v = u - tau x u from rfl,map_sub,tau2,neg_sub]
  have j : v - mu x v ∈ jointAt x n :=
    ⟨Submodule.sub_mem _ r.1 (mu_through r.1),negative_mem.mpr
      ⟨Submodule.sub_mem _ r.2 (mirror_both r.2),by rw [map_sub,mu2,neg_sub]⟩⟩
  rw [project_cls]
  have e : u = Q x p - sigma x (Q x p) := map_sub (Q x) _ _
  simpa only [v,e,anti] using j

def probes (x : Params) (n : ℕ) := (words (Entry 4) ℂ n).map (project x)
def multiples (x : Params) (n : ℕ) := (rows (equations (data x)) n).map (project x)

theorem image (x : Params) (n : ℕ) :
    (probes x n).map (Q x).toLinearMap = jointAt x n := by
  apply le_antisymm
  · rintro _ ⟨_,⟨p,h,rfl⟩,rfl⟩
    exact projected_in h
  intro y h
  obtain ⟨p,k,e⟩ := h.1
  change Q x p = y at e
  refine ⟨(8:ℂ)⁻¹ • project x p,Submodule.smul_mem _ _ ⟨p,k,rfl⟩,?_⟩
  change Q x _ = y
  rw [map_smul,project_cls,e,anti_mul h.2,inv_smul_smul₀ (by norm_num : (8:ℂ) ≠ 0)]

theorem annihilate {p : Pol4} (h : p ∈ multiples x n) : Q x p = 0 := by
  obtain ⟨q,k,rfl⟩ := h
  have e : Q x q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (rows_le _ _ k)
  simp only [project_cls,e,anti,map_zero,sub_zero]

#print axioms image
#print axioms annihilate

end SP03.SymmetricCut
end
