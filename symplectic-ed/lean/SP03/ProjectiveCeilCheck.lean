module
public import SP03.ProjectiveCeilScalar
public import SP03.PolarLines

/-! Arithmetic for the scalar chart certificates. A block is stored as
two matrices over the prime field, to be read at any root of z² = −43.
All numerical checks use kernel reduction in ZMod 1009. -/
@[expose] public section
noncomputable section
namespace SP03.Series.ProjectiveCeil
open Matrix Polar.Chart
set_option maxHeartbeats 800000

abbrev Base := ZMod 1009
abbrev Pair := Sq 4 Base × Sq 4 Base
def rad : Base := 966
def prod (X Y : Pair) : Pair :=
  (X.1 * Y.1 + rad • (X.2 * Y.2), X.1 * Y.2 + X.2 * Y.1)
def tr (X : Pair) : Pair := (X.1ᵀ, X.2ᵀ)
def scalar (d : Base) : Pair := (d • (1 : Sq 4 Base), 0)

structure Seed where
  A : Pair
  B : Pair
  C : Pair
  D : Pair

def Seed.flip (W : Seed) : Seed := ⟨tr W.A, tr W.C, tr W.B, tr W.D⟩

structure Witness where
  P : Pair
  U : Pair
  V : Pair
  d : Base

abbrev Checked (W : Seed) (w : Witness) : Prop :=
  prod w.P W.A = scalar 1 ∧ prod W.A w.U = W.C ∧ prod W.C w.U = -W.A ∧
  prod W.A w.V = W.B ∧ prod W.C w.V = W.D ∧
  prod w.U w.V + prod w.V w.U = scalar w.d ∧ w.d ≠ 0

variable {K : Type} [Field K] (f : Base →+* K) {z : K}

def read (z : K) (X : Pair) : Sq 4 K := f.mapMatrix X.1 + z • f.mapMatrix X.2

theorem read_smul (d : Base) (X : Sq 4 Base) :
    f.mapMatrix (d • X) = f d • f.mapMatrix X := by
  ext i j
  exact map_mul f d (X i j)

theorem read_scalar (d : Base) : read f z (scalar d) = f d • (1 : Sq 4 K) := by
  simp only [read,scalar,read_smul,map_one,map_zero,smul_zero,add_zero]

theorem read_add (X Y : Pair) : read f z (X+Y) = read f z X + read f z Y := by
  simp only [read, Prod.fst_add, Prod.snd_add, map_add,smul_add]
  abel

theorem read_neg (X : Pair) : read f z (-X) = -read f z X := by
  simp only [read,Prod.fst_neg,Prod.snd_neg,map_neg,smul_neg,neg_add]

theorem read_prod (h : z*z = f rad) (X Y : Pair) :
    read f z (prod X Y) = read f z X * read f z Y := by
  simp only [read,prod,map_add,read_smul,map_mul,smul_add,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,h]
  abel

theorem read_tr (X : Pair) : read f z (tr X) = (read f z X)ᵀ := by
  rw [read,read,tr,transpose_add,transpose_smul]
  rfl

theorem checked_action {W : Seed} {w : Witness} (h : z*z = f rad) (a : Checked W w) :
    Action (read f z W.A) (read f z W.B) (read f z W.C) (read f z W.D)
      (read f z w.P) (read f z w.U) (read f z w.V) (f w.d) := by
  obtain ⟨p,t,b,u,v,d,n⟩ := a
  constructor
  · rw [← read_prod f h,p,read_scalar,map_one,one_smul]
  · rw [← read_prod f h,t]
  · rw [← read_prod f h,b,read_neg]
  · rw [← read_prod f h,u]
  · rw [← read_prod f h,v]
  · rw [← read_prod f h,← read_prod f h,← read_add,d,read_scalar]
  · exact (map_ne_zero_iff f f.injective).mpr n

def member (W : Seed) (z : K) (S : Sq 4 K) (e : K) : Mat 4 K :=
  fromBlocks (twist S (read f z W.A)) (e • twist S (read f z W.B))
    (e • twist S (read f z W.C)) (twist S (read f z W.D))

def Orbit (W : Seed) (Y : Mat 4 K) : Prop :=
  ∃ (z : K) (S : Sq 4 K) (e x : K), z*z = f rad ∧ S*S = 1 ∧ e*e = 1 ∧ x ≠ 0 ∧
    (Y = x • member f W z S e ∨ Y = x • (member f W z S e)ᵀ)

theorem member_transpose (W : Seed) (S : Sq 4 K) (e : K) :
    (member f W z S e)ᵀ = member f W.flip z Sᵀ e := by
  simp only [member,Seed.flip,fromBlocks_transpose,twist,transpose_mul,
    transpose_smul,read_tr,Matrix.mul_assoc]

theorem clean_orbit {W : Seed} {p q : Witness} {Y : Mat 4 K} (a : Checked W p)
    (b : Checked W.flip q) (h : Orbit f W Y) : Clean Y ∧ Clean Yᵀ := by
  obtain ⟨z,S,e,x,t,s,u,n,k⟩ := h
  have two : (2 : K) ≠ 0 := by
    have v := (map_ne_zero_iff f f.injective).mpr (by decide +kernel : (2 : Base) ≠ 0)
    rwa [map_ofNat] at v
  have l : Clean (member f W z S e) := ((checked_action f t a).conjugate s u).clean two
  have r : Clean (member f W z S e)ᵀ := by
    rw [member_transpose]
    have j : Sᵀ*Sᵀ = 1 := by rw [← transpose_mul,s,transpose_one]
    exact ((checked_action f t b).conjugate j u).clean two
  rcases k with rfl|rfl
  · rw [transpose_smul]
    exact ⟨l.scale n,r.scale n⟩
  rw [transpose_smul,transpose_transpose]
  exact ⟨r.scale n,l.scale n⟩

#print axioms clean_orbit
end SP03.Series.ProjectiveCeil
end
