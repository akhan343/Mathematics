module
public import SP03.SymmetricCutThirtyTwo

/-! The three involutions preserve the space of orbit equations. They therefore
act on the 32-variable polynomial ring before imposing any quadratic equations,
even when the chosen linear section is not equivariant. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Triple

set_option maxHeartbeats 2000000
variable {x : Params} (c : Chart (data x))

abbrev Small := Chart.Small 4 ℂ
abbrev EndPol := Pol4 →ₐ[ℂ] Pol4

theorem T_form (Y : M) : T (Compress.form 4 ℂ Y) = Compress.form 4 ℂ Yᵀ := by
  simp only [Compress.form,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,TX,transpose_apply]
  rw [Finset.sum_comm]

theorem B_form (Y : M) : B (Compress.form 4 ℂ Y) = Compress.form 4 ℂ (mirror Y) := by
  simp only [Compress.form,LinearMap.coe_mk,AddHom.coe_mk,map_sum,BX,mirror,
    mul_diagonal,diagonal_mul,MvPolynomial.smul_eq_C_mul,map_mul,eps,show ∀ z : ℂ, B (C z) = C z from B.commutes]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem S_form (x : Params) (Y : M) :
    (sign x).subst (Compress.form 4 ℂ Y) = Compress.form 4 ℂ ((sign x).act Y) := by
  simp only [Compress.form,LinearMap.coe_mk,AddHom.coe_mk,map_sum,SX,Odd.Signs.entry,
    MvPolynomial.smul_eq_C_mul,map_mul,
    show ∀ z : ℂ, (sign x).subst (C z) = C z from (sign x).subst.commutes]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change C (Y j i) * (C (sg j) * X (j,i) * C (sg i)) =
    C (sg j) * C (Y j i) * C (sg i) * X (j,i)
  ring

theorem mirror_action (Y : Block 4 ℂ) : mirror (action Y) = action (-Yᵀ) := by
  ext i j
  cases i <;> cases j <;> simp [mirror,action,parity] <;> ring

def signBlock (Y : Block 4 ℂ) : Block 4 ℂ :=
  of fun i j => sg (.inl i) * Y i j * sg (.inl j)

theorem S_action (x : Params) (Y : Block 4 ℂ) :
    (sign x).act (action Y) = action (signBlock Y) := by
  ext i j
  rw [Odd.Signs.entry]
  change sg i * action Y i j * sg j = _
  have h (i : Fin 4) : sg (.inr i) = sg (.inl i) := rfl
  cases i <;> cases j <;> simp [action,signBlock,h] <;> ring

def invariant (x : Params) (f : EndPol) :=
  ∀ p : Gen 4 ℂ, ∃ q, f (Compress.form 4 ℂ (Compress.move (data x) p)) = Compress.form 4 ℂ (Compress.move (data x) q)

theorem T_invariant (x : Params) : invariant x T := by
  rintro ⟨u,v⟩
  refine ⟨(-v,-u),?_⟩
  rw [T_form]
  have n (w : Block 4 ℂ) : action (-w) = - action w := by
    simpa using action_smul (-1 : ℂ) w
  simp only [Compress.move,LinearMap.coe_mk,AddHom.coe_mk,transpose_add,transpose_mul,
    transpose_data,action_skew,n,add_comm]

theorem B_invariant (x : Params) : invariant x B := by
  rintro ⟨u,v⟩
  refine ⟨(-uᵀ,-vᵀ),?_⟩
  rw [B_form]
  have plus (V W : M) : mirror (V + W) = mirror V + mirror W := by
    simp [mirror,Matrix.mul_add,Matrix.add_mul]
  simp only [Compress.move,LinearMap.coe_mk,AddHom.coe_mk,plus,mirror_mul,mirror_data,mirror_action]

theorem S_invariant (x : Params) : invariant x (sign x).subst := by
  rintro ⟨u,v⟩
  refine ⟨(signBlock u,signBlock v),?_⟩
  rw [S_form]
  have k : (sign x).act (data x) = data x :=
    Matrix.ext fun i j => ((sign x).entry _ i j).trans ((sign x).data i j)
  simp only [Compress.move,LinearMap.coe_mk,AddHom.coe_mk,Odd.Signs.add,Odd.Signs.mul,k,S_action]

def descend (f : EndPol) : Small →ₐ[ℂ] Small := (c.shrink.comp f).comp c.expand

theorem intertwine {f : EndPol} (hf : invariant x f) (p : Pol4) :
    descend c f (c.shrink p) = c.shrink (f p) := by
  have e : (descend c f).comp c.shrink = c.shrink.comp f := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    rw [AlgHom.comp_apply,descend,AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,
      show c.shrink (X (i,j)) = _ from aeval_X _ _,Chart.expand_line]
    let V : M := Matrix.single i j 1
    have r : c.sectionMap (c.project V) - V ∈ (Compress.move (data x)).range := by
      rw [← c.kernel,LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,c.right,
        LinearMap.id_apply,sub_self]
    obtain ⟨g,w⟩ := r
    obtain ⟨u,hu⟩ := hf g
    have t := congrArg c.shrink hu
    have z : c.project (Compress.move (data x) u) = 0 := by
      rw [← LinearMap.mem_ker,c.kernel]
      exact ⟨u,rfl⟩
    rw [w,map_sub,map_sub,map_sub,show Compress.form 4 ℂ V=X (i,j) from form_single i j,
      Chart.shrink_form,z,map_zero] at t
    exact sub_eq_zero.mp t
  exact DFunLike.congr_fun e p

def project32 : Small →ₗ[ℂ] Small :=
  (LinearMap.id - (descend c B).toLinearMap).comp
    ((LinearMap.id - (descend c T).toLinearMap).comp
      (LinearMap.id - (descend c (sign x).subst).toLinearMap))

theorem project_shrink (p : Pol4) :
    project32 c (c.shrink p) = c.shrink (project x p) := by
  have eq (f : EndPol) (hf : invariant x f) (q : Pol4) :
      (LinearMap.id - (descend c f).toLinearMap : Small →ₗ[ℂ] Small) (c.shrink q) =
        c.shrink (q - f q) := by
    rw [map_sub,← intertwine c hf]; rfl
  simp only [project32,LinearMap.comp_apply,eq _ (S_invariant x),eq _ (T_invariant x),
    eq _ (B_invariant x)]
  rfl

theorem project_expand (p : Small) :
    project32 c p = c.shrink (project x (c.expand p)) := by
  rw [← project_shrink,c.shrink_expand]

theorem project32_twice (p : Small) :
    project32 c (project32 c p) = (8:ℂ) • project32 c p := by
  rw [project_expand c p,project_shrink,project_twice,map_smul]

#print axioms project32_twice

end SP03.SymmetricCut.Compressed
end
