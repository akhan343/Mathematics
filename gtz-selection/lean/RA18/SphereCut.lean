module
public import RA18.SphereScore
public import RA18.Joint
@[expose] public section

/-! The joint disjunction and the pointwise certificate conditions. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1200000
set_option linter.style.longLine false

structure Cut (x y z : ℝ) (v l m : Vec) (s t R : ℝ) : Prop where
  nonneg : 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ R
  bound : ∀ u r : ℝ, quad (H x y z) (u • l+r • m) ≤ R*(u^2+r^2)
  strict : (R+((l ⬝ᵥ v)^2+(m ⬝ᵥ v)^2))*(2+2*Real.sqrt (D x y z)) < (s+t)^2

def Side (x y z : ℝ) (v l : Vec) (s : ℝ) (u : Vec) :=
  Further x y z v u ∧ (l ⬝ᵥ u)^2 ≤ s^2*quad (G x y z) u

def End (x y z : ℝ) (v : Vec) :=
  Separated x y z (some v) (Further x y z v) ∨
    ∃ (l m : Vec) (s t R : ℝ), Cut x y z v l m s t R ∧
      Separated x y z (some v) (Side x y z v l s) ∧
      Separated x y z (some v) (Side x y z v m t)

def Closed (x y z : ℝ) :=
  Separated x y z none (First x y z) ∨
    ∀ v : Vec, Fourth x y z v → End x y z v

def Cover := ∀ i j k : ℤ, Initial i j k → ∀ x y z : ℝ,
  InBox i j k x y z → Domain x y z → Closed x y z

variable {A : Rows} {w : Weights} {a b c v l m : Vec} {x y z s t R : ℝ}
    {σ : Equiv.Perm Six} {p : Idx → Vec}

lemma Coords.signed (h : Coords A w a b c x y z σ p) (i : Idx) (l : Vec) :
    ∃ y : Vec, Members A y ∧ testRow (tri a b c) l ⬝ᵥ y = |l ⬝ᵥ p i| := by
  rcases le_total 0 (l ⬝ᵥ p i) with hp|hp
  · exact ⟨_,h.residual i,by rw [h.dual,abs_of_nonneg hp]⟩
  · exact ⟨_,(h.residual i).neg,by rw [dotProduct_neg,h.dual,abs_of_nonpos hp]⟩

lemma Base.test_bound (h : Base A w a b c x y z)
    (he : Cut x y z v l m s t R) :
    Joint.Bound (testRow (tri a b c) l) (testRow (tri a b c) m) R := by
  intro u r
  have hh := he.bound u r
  rw [quad,h.metric] at hh
  have hlin : testRow (tri a b c) (u • l+r • m) =
      u • testRow (tri a b c) l + r • testRow (tri a b c) m := by
    unfold testRow
    rw [mulVec_add,mulVec_smul,mulVec_smul]
  rwa [hlin] at hh
theorem Coords.cut (h : Coords A w a b c x y z σ p) (j : Idx)
    (he : Cut x y z (p j) l m s t R)
    (hf : ∀ i, Further x y z (p j) (p i)) :
    (∀ i, Side x y z (p j) l s (p i)) ∨ (∀ i, Side x y z (p j) m t (p i)) := by
  by_contra! hn
  obtain ⟨⟨i,hi⟩,⟨k,hk⟩⟩ := hn
  have hi' : s < |l ⬝ᵥ p i| := by
    by_contra! hs
    apply hi
    refine ⟨hf i,?_⟩
    rw [h.normal,mul_one,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hs _
  have hk' : t < |m ⬝ᵥ p k| := by
    by_contra! ht
    apply hk
    refine ⟨hf k,?_⟩
    rw [h.normal,mul_one,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  obtain ⟨u,hu,eu⟩ := h.signed i l
  obtain ⟨v,hv,ev⟩ := h.signed k m
  have hvol := members_max h.top (h.residual j) hu hv
  have hunit := (h.residual j).unit h.bad.unit
  have hunit' := hu.unit h.bad.unit
  have hunit'' := hv.unit h.bad.unit
  rw [h.vol,vol_gram hunit hunit' hunit''] at hvol
  have hb := Joint.volume_cut _ _ _ _ _ (d:=Real.sqrt (D x y z))
    hunit hunit' hunit'' he.nonneg.2.2 (Real.sqrt_nonneg _) (h.test_bound he)
    (by rw [Real.sq_sqrt h.dom.pos.le,Joint.det3sq]; linarith only [hvol])
  rw [eu,ev,h.dual,h.dual] at hb
  exact (pow_lt_pow_left₀ (add_lt_add hi' hk')
    (add_nonneg he.nonneg.1 he.nonneg.2.1) (show 2 ≠ 0 by decide)).not_ge
    (hb.trans he.strict.le)

lemma Coords.open_point (h : Coords A w a b c x y z σ p) : ¬Closed x y z := by
  rintro (h3|h4)
  · exact h.separate _ h.first none h3
  obtain ⟨j,hj,hh⟩ := h.fourth
  rcases h4 (p j) hj with he|⟨l,m,s,t,r,hcut,hl,hm⟩
  · exact h.separate _ hh (some j) he
  rcases h.cut j hcut hh with hu|hu
  · exact h.separate _ hu (some j) hl
  · exact h.separate _ hu (some j) hm

/-- Unconditional reduction from failure to a point left unclosed by
all legitimate separators. -/
theorem weak_reduction (hn : ¬WeakStatement) :
    ∃ (i j k : ℤ) (x y z : ℝ), Initial i j k ∧ InBox i j k x y z ∧
      Domain x y z ∧ ¬Closed x y z := by
  unfold WeakStatement at hn
  push Not at hn
  obtain ⟨ι,fi,A,w,hu,hw,hi,hm,hf⟩ := hn
  let _ : Fintype ι := fi
  obtain ⟨B,m,hb⟩ := Sphere.compress (A:=A) hu hw hi hm hf
  obtain ⟨a,b,c,x,y,z,h⟩ := hb.base
  obtain ⟨σ,p,hp⟩ := h.coordinates
  obtain ⟨i,j,k,h1,h2⟩ := root_cover h.dom
  exact ⟨i,j,k,x,y,z,h1,h2,h.dom,hp.open_point⟩

theorem of_weak (h : WeakStatement) : Statement := by
  intro ι fi A w hu hw hi
  by_contra hn
  exact hn (tight_wins hu (h A w hu hw hi (missing hu hn).weak))

theorem reduction (hn : ¬Statement) :
    ∃ (i j k : ℤ) (x y z : ℝ), Initial i j k ∧ InBox i j k x y z ∧
      Domain x y z ∧ ¬Closed x y z :=
  weak_reduction (fun h => hn (of_weak h))

theorem weak_of_cover (hc : Cover) : WeakStatement := by
  by_contra hn
  obtain ⟨i,j,k,x,y,z,h1,h2,h3,h4⟩ := weak_reduction hn
  exact h4 (hc i j k h1 x y z h2 h3)

/-- The pointwise cover is a premise, not a generated theorem. -/
theorem of_cover (hc : Cover) : Statement := by
  by_contra hn
  obtain ⟨i,j,k,x,y,z,h1,h2,h3,h4⟩ := reduction hn
  exact h4 (hc i j k h1 x y z h2 h3)

#print axioms Coords.cut
#print axioms weak_of_cover
#print axioms reduction
#print axioms of_cover
end RA18.Sphere
