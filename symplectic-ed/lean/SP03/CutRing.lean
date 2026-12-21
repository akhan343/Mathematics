module
public import SP03.ThinTest

/-! Homogeneous boundary equations over an arbitrary coefficient ring. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
open PrimeFiber PrimeLift Compress
variable {R T : Type} [CommRing R] [CommRing T] {S : Set (Entry m)}


def linear (U Z : Mat m R) :=
  let A := Uᵀ*Z-Zᵀ*U
  A*J₀ m R-J₀ m R*Aᵀ

structure Cone (S : Set (Entry m)) (U Z : Mat m R) : Prop where
  square : quadratic Z=0
  dual : quadratic Zᵀ=0
  right : linear U Z=0
  left : linear Uᵀ Zᵀ=0
  marked : ∀ i j, (i,j)∈S → Z i j=0

theorem at_zero (h : SP03.Series.side 0 Y) : quadratic Y=0 := by
  obtain ⟨a,b⟩ := central_side_eq.mp h
  rw [skew,residual,zero_sub,transpose_neg,Matrix.neg_mul,Matrix.neg_mul,transpose_neg,neg_neg] at b
  have k : (Yᵀ*Y*std m ℂ)ᵀ= -(Yᵀ*Y*std m ℂ) := neg_eq_iff_eq_neg.mp b
  change Yᵀ*std m ℂ*Y-(Yᵀ*Y*std m ℂ+(Yᵀ*Y*std m ℂ)ᵀ)=0
  rw [a,k,add_neg_cancel,sub_zero]

theorem from_direction {D : ComplexMat m} (h : central 0 Y) (u : Orth D Y)
    (v : Orth Dᵀ Yᵀ) (z : ∀ i j, (i,j)∈S → Y i j=0) : Cone S D Y :=
  ⟨at_zero h.1,at_zero (by simpa only [transpose_zero] using h.2),sub_eq_zero.mpr u,
    sub_eq_zero.mpr v,z⟩

theorem map_lin (f : R →+* T) (U Z : Mat m R) :
    f.mapMatrix (linear U Z)=linear (f.mapMatrix U) (f.mapMatrix Z) := by
  have j : f.mapMatrix (J₀ m R)=J₀ m T := by
    rw [J₀,J₀,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]
  have t (M : Mat m R) : f.mapMatrix Mᵀ=(f.mapMatrix M)ᵀ := rfl
  simp only [linear,map_sub,map_mul,j,t]

theorem map_quad (f : R →+* T) (Z : Mat m R) :
    f.mapMatrix (quadratic Z)=quadratic (f.mapMatrix Z) := by
  have j : f.mapMatrix (-Matrix.J (Fin m) R)= -Matrix.J (Fin m) T := by
    rw [map_neg,RingHom.mapMatrix_apply,Matrix.map_J]
  have t (M : Mat m R) : f.mapMatrix Mᵀ=(f.mapMatrix M)ᵀ := rfl
  simp only [quadratic,map_sub,map_mul,map_add,j,t]

variable {U Z : Mat m R}

theorem Cone.map (h : Cone S U Z) (f : R →+* T) :
    Cone S (f.mapMatrix U) (f.mapMatrix Z) := by
  have t (M : Mat m R) : f.mapMatrix Mᵀ=(f.mapMatrix M)ᵀ := rfl
  constructor
  · rw [← map_quad,h.square,map_zero]
  · rw [← t,← map_quad,h.dual,map_zero]
  · rw [← map_lin,h.right,map_zero]
  · rw [← t,← t,← map_lin,h.left,map_zero]
  intro i j e
  exact (congrArg f (h.marked i j e)).trans (map_zero _)

theorem reflect (f : R →+* T) (inj : Function.Injective f)
    (h : Cone S (f.mapMatrix U) (f.mapMatrix Z)) : Cone S U Z := by
  have t (M : Mat m R) : f.mapMatrix Mᵀ=(f.mapMatrix M)ᵀ := rfl
  refine ⟨?_,?_,?_,?_,fun i j e => inj ((h.marked i j e).trans (map_zero f).symm)⟩ <;>
    apply Matrix.map_injective inj <;> change f.mapMatrix _=f.mapMatrix _
  · rw [map_quad,map_zero,h.square]
  · rw [map_quad,t,map_zero,h.dual]
  · rw [map_lin,map_zero,h.right]
  · rw [map_lin,t,t,map_zero,h.left]

end SP03.Series.Gauge.Plane.Pole.Cut
