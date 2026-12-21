module
public import SP03.SteinSpectrum

/-! A common polynomial numerator for the rational Stein map. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

variable {R L : Type} [CommRing R] [CommRing L]
def den (C : Block m R) := (C+1).det * (pencil C 1).det
def cramer (C y : Block m R) : Block m R :=
  let t := (C+1)*y+yᵀ*(C+1)ᵀ
  let v := (pencil C 1).adjugate *ᵥ (fun i : Cell m => t i.1 i.2)
  of fun i j => v (i,j)
def num (b c C : Block m R) :=
  let S := (C+1).det • cramer C bᵀ
  let T := (C+1).det • cramer Cᵀ c
  let W := (pencil C 1).det • (C+1).adjugateᵀ
  T*C*S - den C • (c*S+T*b) + (16:R) • (W*W)

theorem map_pencil (f : R →+* L) (C : Block m R) :
    (pencil C 1).map f = pencil (C.map f) 1 := by
  have e (A : Block m R) : (tensor A).map f=tensor (A.map f) := by
    ext; simp [tensor]
  rw [pencil,pencil,Matrix.map_sub f (map_sub f),e,e,Matrix.map_one f (map_zero f) (map_one f)]

theorem map_den (f : R →+* L) (C : Block m R) : f (den C)=den (C.map f) := by
  have e {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
      f A.det=(A.map f).det := f.map_det A
  rw [den,den,map_mul,e,e,map_pencil,Matrix.map_add f (map_add f),
    Matrix.map_one f (map_zero f) (map_one f)]

theorem map_cramer (f : R →+* L) (C y : Block m R) :
    (cramer C y).map f=cramer (C.map f) (y.map f) := by
  let t := (C+1)*y+yᵀ*(C+1)ᵀ
  let v := fun i : Cell m => t i.1 i.2
  have e : (pencil C 1).adjugate.map f = ((pencil C 1).map f).adjugate :=
    f.map_adjugate (pencil C 1)
  have w : f ∘ v = fun i : Cell m => t.map f i.1 i.2 := rfl
  have l : t.map f = (C.map f+1)*(y.map f)+(y.map f)ᵀ*(C.map f+1)ᵀ := by
    simp only [t,Matrix.map_add f (map_add f),Matrix.map_one f (map_zero f) (map_one f),
      Matrix.map_mul,Matrix.transpose_map]
  ext i j
  change f (((pencil C 1).adjugate *ᵥ v) (i,j)) = _
  rw [RingHom.map_mulVec,e,map_pencil,w,l]
  rfl

theorem map_num (f : R →+* L) (b c C : Block m R) :
    (num b c C).map f = num (b.map f) (c.map f) (C.map f) := by
  have e {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
      f A.det=(A.map f).det := f.map_det A
  have t (a : R) (A : Block m R) : (a • A).map f=f a • A.map f :=
    Matrix.map_smulₛₗ f f a (map_mul f a) A
  have w (A : Block m R) : A.adjugate.map f=(A.map f).adjugate := f.map_adjugate A
  simp only [num,Matrix.map_add f (map_add f),Matrix.map_sub f (map_sub f),
    Matrix.map_one f (map_zero f) (map_one f),Matrix.map_mul,Matrix.transpose_map,
    t,e,w,map_cramer,map_den,map_pencil,map_ofNat]

variable {C : Sq m}

theorem den_ne : den C≠0 ↔ Omega C := by
  rw [den,mul_ne_zero_iff,← isUnit_iff_ne_zero,← isUnit_iff_ne_zero,omega_iff,← reciprocal_criterion]
  exact ⟨fun p => p.2,fun p => ⟨plus_unit p,p⟩⟩

theorem adj {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (h : IsUnit A.det) :
    A.adjugate=A.det • A⁻¹ := by
  calc
    A.adjugate = A.adjugate*A*A⁻¹ := by rw [Matrix.mul_assoc,mul_nonsing_inv _ h,Matrix.mul_one]
    _ = _ := by rw [adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

theorem cramer_spec (h : Regular C) (b : Sq m) :
    cramer C b=(operator C).det • solve C (rhs C b) := by
  have k : (pencil C 1).adjugate=(operator C).det • (operator C)⁻¹ := adj h
  change unvec ((pencil C 1).adjugate *ᵥ vec (rhs C b)) = _
  rw [k,smul_mulVec]
  rfl

theorem num_spec (o : Omega C) (b c : Sq m) : num b c C=den C^2 • psi b c C := by
  have s : (C+1).det • cramer C bᵀ=den C • first b C := by
    rw [cramer_spec o.2,smul_smul]; rfl
  have t : (C+1).det • cramer Cᵀ c=den C • second c C := by
    have e : operator Cᵀ=(operator C)ᵀ := by
      have w (A : Sq m) : (tensor A)ᵀ=tensor Aᵀ := rfl
      rw [operator,operator,pencil,pencil,transpose_sub,w,w,transpose_one]
    rw [cramer_spec (regular_trans o.2),e,det_transpose,smul_smul]; rfl
  have w : (pencil C 1).det • (C+1).adjugateᵀ=den C • (C+1)⁻¹ᵀ := by
    rw [adj (plus_unit o.2),transpose_smul,smul_smul,mul_comm,den]
  unfold num
  dsimp only
  rw [s,t,w,psi_formula o]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,smul_sub,pow_two,
    mul_comm (16:ℂ),← sub_sub]
end SP03.Stein
