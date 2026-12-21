module
public import SP03.SliceSystem

/-! Cramer reduction of arbitrary translated fibres on the invertible locus. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]
variable {U Z : ComplexMat m} {A B : Thin m r}

open MvPolynomial TrivSqZeroExt
variable {R' : Type} [CommRing R']

def residual (J V : Mat m R) (y : Full m r → R) (p : Param r → R) (i : Param r) : R :=
  let M := op J V p
  quad J (M.adjugate *ᵥ vec y) M.det i - M.det^2 * par y i

theorem scale_quad (J : Mat m R) (v : Row m r → R) (s : R) (i : Param r) :
    quad J (s • v) s i = s^2 * quad J v 1 i := by
  have a : fstM (s • v) = s • (fstM v) := rfl
  have b : sndM (s • v) = s • (sndM v) := rfl
  simp only [quad,a,b,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul,pow_two,one_mul]
  split_ifs <;> ring

theorem of_linear {J V : Mat m R} {p : Param r → R} {y : Full m r → R}
    {v : Row m r → R} (t : op J V p *ᵥ v = vec y) (i : Param r) :
    residual J V y p i=(op J V p).det^2 * (quad J v 1 i-par y i) := by
  unfold residual
  dsimp only
  rw [← t,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,scale_quad,mul_sub]

theorem residual_map (f : R →+* R') (J V : Mat m R) (y : Full m r → R)
    (p : Param r → R) (i : Param r) :
    f (residual J V y p i) = residual (J.map f) (V.map f) (f ∘ y) (f ∘ p) i := by
  have t := f.map_det (op J V p)
  have w : (op J V p).adjugate.map f=((op J V p).map f).adjugate := f.map_adjugate _
  have b : f ∘ ((op J V p).adjugate *ᵥ vec y) =
      ((op J V p).map f).adjugate *ᵥ vec (f ∘ y) := by
    funext j
    rw [Function.comp_apply,RingHom.map_mulVec,w]
    rfl
  simp only [residual,map_sub,quad_map,b,t,RingHom.mapMatrix_apply,op_map,map_mul,map_pow]
  rfl

def reduced (U : ComplexMat m) (y : Full m r → ℂ) : Param r → Pol (Param r) :=
  residual ((std m ℂ).map C) (U.map C) (C ∘ y) X

theorem red_eval (f : ℂ →+* R) (U : ComplexMat m) (y : Full m r → ℂ) (p : Param r → R)
    (i : Param r) :
    eval₂Hom f p (reduced U y i) = residual ((std m ℂ).map f) (U.map f) (f ∘ y) p i := by
  have b (M : ComplexMat m) : (M.map C).map (eval₂Hom f p)=M.map f :=
    Matrix.ext fun _ _ => eval₂Hom_C _ _ _
  rw [reduced,residual_map,b,b,show eval₂Hom f p ∘ X=p from funext fun _ => eval₂Hom_X' _ _ _,
    show eval₂Hom f p ∘ (C ∘ y)=f ∘ y from funext fun _ => eval₂Hom_C _ _ _]

variable {x y : Full m r → ℂ}

theorem reduced_zero (e : polys (rows r U) x=y) : polys (reduced U y) (par x)=0 := by
  rw [rows_apply] at e
  have t : op (std m ℂ) U (par x) *ᵥ vec x = vec y := congrArg vec e
  funext i
  change eval (par x) _ = _
  rw [show eval (par x) (reduced U y i) = residual (std m ℂ) U y (par x) i
    from red_eval (RingHom.id ℂ) U y _ i,of_linear t]
  have b : quad (std m ℂ) (vec x) 1 i=par y i := congrFun e (.inl i)
  rw [b,sub_self,mul_zero,Pi.zero_apply]

theorem reduced_rigid (e : polys (rows r U) x=y) (b : Rigid (rows r U) x)
    (k : IsUnit (op (std m ℂ) U (par x)).det) :
    Rigid (reduced U y) (par x) := by
  intro z t
  have t₀ := reduced_zero e
  let p := jet (par x) z
  let J := (std m ℂ).map liftC
  let V := U.map liftC
  let M := op J V p
  let f := (fstHom ℂ ℂ ℂ).toRingHom
  have idM (A : ComplexMat m) : (A.map liftC).map f = A := rfl
  have u : M.map f = op (std m ℂ) U (par x) := by
    unfold M J V
    rw [op_map,idM,idM]
    rfl
  have d : IsUnit M.det := by
    rw [isUnit_iff_isUnit_fst]
    change IsUnit (f M.det)
    rw [RingHom.map_det,RingHom.mapMatrix_apply,u]
    exact k
  let v := M⁻¹ *ᵥ vec (liftC ∘ y)
  have l : M *ᵥ v = vec (liftC ∘ y) := by
    rw [show v=M⁻¹ *ᵥ vec (liftC ∘ y) from rfl,mulVec_mulVec,mul_nonsing_inv _ d,one_mulVec]
  have base : f ∘ v = vec x := by
    apply mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr k)
    have g : op (std m ℂ) U (par x) *ᵥ vec x = vec y := congrArg vec ((rows_apply U x).symm.trans e)
    rw [g,← u]
    funext j
    rw [← RingHom.map_mulVec,l]
    rfl
  let w := Sum.elim p v
  have s : system J V w = liftC ∘ y := by
    funext i
    cases i with
    | inr i => exact congrFun l i
    | inl i =>
      have h : residual J V (liftC ∘ y) p i = 0 := by
        rw [← red_eval,t,t₀,Pi.zero_apply,map_zero]
      rw [of_linear l] at h
      exact sub_eq_zero.mp ((d.pow 2).mul_left_cancel (h.trans (mul_zero _).symm))
  have fw : f ∘ w=x := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun base i
  have j : jet x (snd ∘ w) = w := by
    funext i
    exact TrivSqZeroExt.ext (congrFun fw i).symm rfl
  have a := b (snd ∘ w) (fun i => by rw [rows_eval,j,s,e]; rfl)
  exact funext fun i => congrFun a (.inl i)

end SP03.Series.Gauge.Slice
end
