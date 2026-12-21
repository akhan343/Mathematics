module
public import SP03.GaugeJet
public import SP03.Reduced

/-! A square ideal, including the reciprocal of the open condition. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]

open MvPolynomial

abbrev Slot (r : ℕ) := Option (Letter r)
abbrev Poly (r : ℕ) := MvPolynomial (Slot r) ℂ

def read (w : Slot r → R) (b : Bool) : Sq r R := of fun i j => w (some (b,i,j))
def tuple (x : R) (A B : Sq r R) : Slot r → R
  | none => x
  | some (b,i,j) => if b then A i j else B i j

omit [CommRing R] in
theorem tuple_ext {w v : Slot r → R} (z : w none=v none)
    (a : read w true=read v true) (b : read w false=read v false) : w=v := by
  funext i
  rcases i with _|⟨_|_,i,j⟩
  · exact z
  · exact congrArg (fun M => M i j) b
  · exact congrArg (fun M => M i j) a

def assemble (E : Thin m r) (U : ComplexMat m) (f : ℂ →+* R) (w : Slot r → R) :=
  program ((std m ℂ).map f) (U.map f) (E.map f) (f (2:ℂ)⁻¹) (read w true) (read w false)

def rows (E : Thin m r) (U : ComplexMat m) : Slot r → Poly r :=
  let t := assemble E U MvPolynomial.C MvPolynomial.X
  tuple (X none*t.1-1) t.2.1 t.2.2

def Valid (x : R) (c : Output r R) := x*c.1=1 ∧ c.2.1=0 ∧ c.2.2=0

theorem rows_iff (E : Thin m r) (U : ComplexMat m) (f : ℂ →+* R) (w : Slot r → R) :
    (∀ i, eval₂Hom f w (rows E U i)=0) ↔ Valid (w none) (assemble E U f w) := by
  let g := eval₂Hom f w
  have t {ι κ : Type} (A : Matrix ι κ ℂ) : (A.map C).map g=A.map f := by
    ext
    simp [g]
  have k (b : Bool) : (read X b).map g=read w b := by
    ext
    simp [read,g]
  have e : transport g (assemble E U C X) = assemble E U f w := by
    rw [assemble,assemble,map_program,t,t,t,k,k]
    simp [g]
  rw [← e]
  change (∀ i, g (rows E U i)=0) ↔ _
  have u : g (X none)=w none := eval₂Hom_X' _ _ _
  constructor
  · intro p
    refine ⟨?_,Matrix.ext fun i j => p (some (true,i,j)),Matrix.ext fun i j =>
      p (some (false,i,j))⟩
    have a := p none
    simpa only [transport,rows,tuple,map_sub,map_one,map_mul,u,sub_eq_zero] using a
  · rintro ⟨b,t₁,t₂⟩ i
    rcases i with _|⟨_|_,i,j⟩
    · simp only [rows,tuple,map_sub,map_one,map_mul,u,sub_eq_zero]
      exact b
    · exact congrArg (fun M => M i j) t₂
    · exact congrArg (fun M => M i j) t₁

variable {E : Thin m r} {U : ComplexMat m}
def arg (w : Slot r → ℂ) : Args r := (read w true,read w false)
def out (E : Thin m r) (U : ComplexMat m) (p : Args r) :=
  equations (std m ℂ) E (sym p.1) (sym p.2) (system E U p)
theorem at_complex {w : Slot r → ℂ} :
    polys (rows E U) w=0 ↔ Valid (w none) (out E U (arg w)) := by
  rw [funext_iff,← show assemble E U (RingHom.id ℂ) w=out E U (arg w) from rfl]
  exact rows_iff E U (RingHom.id ℂ) w

def Zeros (E : Thin m r) (U : ComplexMat m) := {w // polys (rows E U) w=0}

theorem zeros_locus {w : Slot r → ℂ} (p : polys (rows E U) w=0) :
    locus E U (arg w) := by
  rw [locus,evaluate]
  obtain ⟨x,y⟩ := at_complex.mp p
  exact ⟨(isUnit_of_mul_isUnit_right (show IsUnit (w none * (out E U (arg w)).1) by rw [x]; exact isUnit_one)).ne_zero,y⟩

def inverseArg (E : Thin m r) (U : ComplexMat m) (p : Args r) :=
  tuple (out E U p).1⁻¹ p.1 p.2

def rootEquiv (h : r ≤ m) (U : ComplexMat m) :
    Zeros (incl h ℂ) U ≃ Solutions h U where
  toFun w := ⟨arg w.val,zeros_locus w.property⟩
  invFun p := ⟨inverseArg (incl h ℂ) U p.val,by
    apply at_complex.mpr
    have g := p.property
    rw [locus,evaluate] at g
    exact ⟨inv_mul_cancel₀ g.1,g.2⟩⟩
  left_inv w := by
    apply Subtype.ext
    change inverseArg (incl h ℂ) U (arg w.val)=w.val
    exact tuple_ext (inv_eq_of_mul_eq_one_left (at_complex.mp w.property).1) rfl rfl
  right_inv p := Subtype.ext rfl

end SP03.Series.Gauge
end
