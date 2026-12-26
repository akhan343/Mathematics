module
public import SP03.SymPlaceBoundary
public import SP03.OrbitRing
public import SP03.Central

/-! The two homogeneous quadratic systems and the orbit equations follow
from a normalized pole at the mixed-characteristic place. Only the moment
identities and projective exclusion are separate hypotheses. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole
open Matrix PrimeFiber PrimeLift Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- Both orientations are imposed separately. -/
def Side (Y : Mat m K) : Prop :=
  Yᵀ * J₀ m K * Y = 0 ∧ Yᵀ * Y * J₀ m K = J₀ m K * (Yᵀ * Y)

def Orbit (D Y : Mat m K) : Prop :=
  ∀ A : Mat m K, Aᵀ = -A → J₀ m K * A = A * J₀ m K →
    (Yᵀ * (A * D)).trace = 0 ∧ (Yᵀ * (D * A)).trace = 0

def Moments (D Y : Mat m K) : Prop :=
  let B := Y * Dᵀ
  let C := J₀ m K * Y * J₀ m K * Dᵀ
  B.trace = 0 ∧
    (((B^2).trace = 0 ∧ (B^4).trace = 0) ∨
     ((C * B).trace = 0 ∧ (C * B^3).trace = 0))

def Exclusion (D : Mat m K) : Prop :=
  ∀ Y, Side Y → Side Yᵀ → Orbit D Y → Moments D Y → Y = 0

/-- A pole with integral datum U. The normalization records one entry
equal to 1. The equations on X are the affine critical equations. -/
structure Normalized (U Z : Mat m (O p)) (t : O p) (X : Mat m ℂ_[p]) : Prop where
  ne : t ≠ 0
  small : red p t = 0
  unit : ∃ i j, Z i j = 1
  crit : eqs ((inc p).mapMatrix U) X = 0
  scale : (inc p).mapMatrix Z = inc p t • X

/-- No claim about the moments is needed at points of the unsaturated
leading system that do not arise by such a normalization. -/
def Law (D : Mat m (k p)) : Prop :=
  ∀ (U Z : Mat m (O p)) (t : O p) (X : Mat m ℂ_[p]),
    (red p).mapMatrix U = D → Normalized U Z t X → Moments D ((red p).mapMatrix Z)

section
variable {R S : Type} [CommRing R] [CommRing S]

theorem map_tr (f : R →+* S) (A : Mat m R) :
    f.mapMatrix Aᵀ = (f.mapMatrix A)ᵀ := rfl

theorem map_j (f : R →+* S) :
    f.mapMatrix (J₀ m R) = J₀ m S := by
  rw [J₀,J₀,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]

theorem map_trace (f : R →+* S) (A : Mat m R) :
    f A.trace = (f.mapMatrix A).trace := AddMonoidHom.map_trace f A

/-- Project onto the skew matrices commuting with J, without division. -/
def skewPart (A : Mat m R) :=
  (A - Aᵀ) - J₀ m R * (A - Aᵀ) * J₀ m R

theorem skewPart_map (f : R →+* S) (A : Mat m R) :
    f.mapMatrix (skewPart A) = skewPart (f.mapMatrix A) := by
  simp only [skewPart,map_tr,map_j,map_sub,map_mul]

theorem skewPart_rules (A : Mat m R) :
    (skewPart A)ᵀ = -skewPart A ∧ J₀ m R * skewPart A = skewPart A * J₀ m R := by
  let H := A - Aᵀ
  have e : Hᵀ = -H := by simp [H]
  change (H - J₀ m R * H * J₀ m R)ᵀ = -(H - J₀ m R * H * J₀ m R) ∧ _
  constructor
  · simp only [transpose_sub,transpose_mul,e,jtr,neg_mul,mul_neg,neg_neg,Matrix.mul_assoc]
    abel
  · change J₀ m R * (H - J₀ m R * H * J₀ m R) = (H - J₀ m R * H * J₀ m R) * J₀ m R
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,jsq,
      Matrix.mul_assoc (J₀ m R * H),jsq]
    simp only [neg_mul,Matrix.one_mul,mul_neg,Matrix.mul_one]
    abel

theorem skewPart_fixed {A : Mat m R} (h : Aᵀ = -A) (g : J₀ m R * A = A * J₀ m R) :
    skewPart A = (2:R) • ((2:R) • A) := by
  rw [skewPart,h,sub_neg_eq_add,Matrix.mul_add,Matrix.add_mul,g,Matrix.mul_assoc,jsq]
  simp only [mul_neg,Matrix.mul_one,two_smul]
  abel

end

variable {U Z : Mat m (O p)} {t : O p} {X : Mat m ℂ_[p]}

theorem inc_injective : Function.Injective (inc p) := Subtype.val_injective

theorem scaled {D Y : Mat m (O p)} (c : critical ((inc p).mapMatrix D) X)
    (s : (inc p).mapMatrix Y = inc p t • X) :
    Yᵀ * J₀ m (O p) * Y = (t*t) • J₀ m (O p) ∧
    (((t • D - Y)ᵀ * Y * J₀ m (O p))ᵀ = -((t • D - Y)ᵀ * Y * J₀ m (O p))) := by
  constructor
  · apply Matrix.map_injective (inc_injective (p:=p))
    change (inc p).mapMatrix _ = (inc p).mapMatrix _
    rw [map_mul,map_mul,map_tr,map_j,mul_smul,scale_map,scale_map,map_j,s,transpose_smul,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      show Xᵀ * J₀ m ℂ_[p] * X = J₀ m ℂ_[p] from c.1]
  · apply Matrix.map_injective (inc_injective (p:=p))
    change (inc p).mapMatrix _ = (inc p).mapMatrix _
    rw [map_tr,map_neg,map_mul,map_mul,map_tr,map_j,map_sub,scale_map,s,← smul_sub,
      transpose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      transpose_smul,transpose_smul]
    have a : ((((inc p).mapMatrix D - X)ᵀ * X * J₀ m ℂ_[p]))ᵀ =
        -(((inc p).mapMatrix D - X)ᵀ * X * J₀ m ℂ_[p]) := (polynomial_system.mp c).2
    rw [a,smul_neg,smul_neg]

theorem leading_side (z : red p t = 0) (c : critical ((inc p).mapMatrix U) X)
    (s : (inc p).mapMatrix Z = inc p t • X) : Side ((red p).mapMatrix Z) := by
  obtain ⟨h,e⟩ := scaled c s
  rw [mul_smul] at h
  have h' := congrArg (red p).mapMatrix h
  have e' := congrArg (red p).mapMatrix e
  rw [map_mul,map_mul,map_tr,map_j,scale_map,z,zero_smul] at h'
  rw [map_tr,map_neg,map_mul,map_mul,map_tr,map_j,map_sub,scale_map,z,zero_smul,
      zero_sub,transpose_neg,neg_mul,neg_mul,neg_neg,transpose_neg,transpose_mul,
      transpose_mul,jtr,neg_mul,neg_neg,transpose_transpose] at e'
  exact ⟨h',e'.symm⟩

theorem leading_both (h : Normalized U Z t X) :
    Side ((red p).mapMatrix Z) ∧ Side ((red p).mapMatrix Z)ᵀ := by
  have c : critical ((inc p).mapMatrix U) X := by
    apply polynomial_system.mpr
    exact Series.Gauge.Plane.Pole.Compress.split (isUnit_iff_ne_zero.mpr two_ne_zero) h.crit
  exact ⟨leading_side h.small c h.scale,
    leading_side (U:=Uᵀ) (Z:=Zᵀ) h.small (Series.transpose_branch c)
      (by rw [map_tr,h.scale,transpose_smul])⟩

theorem orbit_raw (h : Normalized U Z t X) (A : Mat m (O p)) :
    (Zᵀ * (skewPart A * U)).trace = 0 ∧ (Zᵀ * (U * skewPart A)).trace = 0 := by
  obtain ⟨a,b⟩ := skewPart_rules ((inc p).mapMatrix A)
  obtain ⟨r,s⟩ := normal_pair (isUnit_iff_ne_zero.mpr two_ne_zero) h.crit a b
  constructor
  · apply inc_injective (p:=p)
    rw [map_trace,map_zero,map_mul,map_mul,map_tr,skewPart_map,h.scale,transpose_smul,
      Matrix.smul_mul,trace_smul,r,smul_zero]
  · apply inc_injective (p:=p)
    rw [map_trace,map_zero,map_mul,map_mul,map_tr,skewPart_map,h.scale,transpose_smul,
      Matrix.smul_mul,trace_smul,s,smul_zero]

theorem leading_orbit (two : IsUnit (2 : k p)) (h : Normalized U Z t X) :
    Orbit ((red p).mapMatrix U) ((red p).mapMatrix Z) := by
  intro A a b
  choose R e using fun i j => IsLocalRing.residue_surjective (A i j)
  let H : Mat m (O p) := Matrix.of R
  have t : (red p).mapMatrix H = A := Matrix.ext e
  obtain ⟨u,v⟩ := orbit_raw h H
  have r := congrArg (red p) u
  have s := congrArg (red p) v
  simp only [map_trace,map_zero,map_mul,map_tr,skewPart_map,t,skewPart_fixed a b,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul] at r s
  have cancel {x : k p} (q : 2 * (2 * x) = 0) : x = 0 :=
    two.mul_left_cancel (two.mul_left_cancel (by rw [q,mul_zero,mul_zero]))
  exact ⟨cancel r,cancel s⟩

#print axioms leading_both
#print axioms leading_orbit
end SP03.SymmetricCut.Place.TracePole
end
