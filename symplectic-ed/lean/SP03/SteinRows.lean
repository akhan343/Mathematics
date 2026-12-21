module
public import SP03.SteinNumerator
public import SP03.SteinLift

/-! A saturated polynomial system on m²+1 variables. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

abbrev Slot (m : ℕ) := Option (Cell m)
variable {R L : Type} [CommRing R] [CommRing L]
def read (x : Slot m → R) : Block m R := of fun i j => x (some (i,j))
def write (u : R) (C : Block m R) : Slot m → R
  | none => u
  | some (i,j) => C i j
def evaluate (b c d : Block m R) (x : Slot m → R) :=
  write (x none * den (read x) - 1) (num b c (read x) - den (read x)^2 • d)

theorem map_evaluate (f : R →+* L) (b c d : Block m R) (x : Slot m → R) :
    f ∘ evaluate b c d x = evaluate (b.map f) (c.map f) (d.map f) (f ∘ x) := by
  have e (a : R) (B : Block m R) : (a • B).map f = f a • B.map f :=
    Matrix.map_smulₛₗ f f a (map_mul f a) B
  have w (a : R) (B : Block m R) : f ∘ write a B=write (f a) (B.map f) := by
    funext i
    cases i <;> rfl
  rw [evaluate,w,map_sub,map_mul,map_one,map_den,Matrix.map_sub f (map_sub f),map_num,e,map_pow,map_den]
  rfl

open MvPolynomial
def rows (b c d : Block m R) : Slot m → MvPolynomial (Slot m) R :=
  evaluate (b.map C) (c.map C) (d.map C) X

theorem specialize (f : R →+* L) (b c d : Block m R) (x : Slot m → L)
    (g : MvPolynomial (Slot m) R →+* L) (k : ∀ r, g (C r)=f r) (v : ∀ i, g (X i)=x i) :
    g ∘ rows b c d = evaluate (b.map f) (c.map f) (d.map f) x := by
  have h (A : Block m R) : (A.map C).map g = A.map f := Matrix.ext fun i j => k _
  rw [rows,map_evaluate,h,h,h,show g ∘ X=x by exact funext v]

theorem map_rows (f : R →+* L) (b c d : Block m R) :
    (fun i => MvPolynomial.map f (rows b c d i)) = rows (b.map f) (c.map f) (d.map f) := by
  have e := specialize (C.comp f : R →+* MvPolynomial (Slot m) L) b c d X
    (MvPolynomial.map f) (fun r => map_C f r) (fun i => map_X f i)
  exact e

variable {b c d : Sq m} {x : Slot m → ℂ}

theorem polys_rows (b c d : Sq m) (x : Slot m → ℂ) :
    polys (rows b c d) x=evaluate b c d x :=
  specialize (RingHom.id ℂ) b c d x (MvPolynomial.eval x) (fun _ => eval_C _) (fun _ => eval_X _)

theorem vanishing :
    polys (rows b c d) x=0 ↔
      (Omega (read x) ∧ psi b c (read x)=d) ∧ (den (read x))⁻¹=x none := by
  rw [polys_rows]
  have z (a : ℂ) (Y : Sq m) : write a Y=0 ↔ a=0 ∧ Y=0 := by
    constructor
    · intro h
      exact ⟨congrFun h none,Matrix.ext fun i j => congrFun h (some (i,j))⟩
    · rintro ⟨rfl,rfl⟩
      funext i
      cases i <;> rfl
  rw [evaluate,z,sub_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨u,v⟩
    have n : den (read x)≠0 := right_ne_zero_of_mul (u ▸ one_ne_zero)
    have h := den_ne.mp n
    rw [num_spec h] at v
    exact ⟨⟨h,smul_right_injective _ (pow_ne_zero 2 n) v⟩,inv_eq_of_mul_eq_one_left u⟩
  · rintro ⟨⟨h,v⟩,u⟩
    rw [← u,inv_mul_cancel₀ (den_ne.mpr h),num_spec h,v]
    exact ⟨rfl,rfl⟩

def zeroEquiv (b c d : Sq m) : {x // polys (rows b c d) x=0} ≃ Fiber b c d where
  toFun x := ⟨read x.val,(vanishing.mp x.property).1⟩
  invFun C := ⟨write (den C.val)⁻¹ C.val,vanishing.mpr ⟨C.property,rfl⟩⟩
  left_inv x := Subtype.ext (funext fun i => by
    cases i
    · exact (vanishing.mp x.property).2
    · rfl)
  right_inv _ := Subtype.ext rfl

theorem zeros_count (a : Independent b c d) :
    Nonempty ({x // polys (rows b c d) x=0} ≃ Fin (edDegree m)) := by
  obtain ⟨e⟩ := degree a
  exact ⟨(zeroEquiv b c d).trans e⟩

end SP03.Stein
