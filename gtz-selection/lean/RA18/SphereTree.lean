module
public import RA18.SphereGreedy
public import RA18.SphereReject
@[expose] public section

/-! Finite cover rules. The external certificate itself is not a Lean theorem. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

/-- Local tests use scaled integer upper bounds on each of the four
direction triangles, with the checker in SphereReject. -/
def Certificate (B : Box) (T : Triangle) (x y z : ℝ) (v : Option Vec) (P : Vec → Prop) :=
  NoDirection P ∨
  ∃ (L : Mat) (τ C U lb : ℝ) (b : Scores),
    cap x y z ≤ C ∧ C ≤ 3/4 ∧
    (∀ u, v=some u → ∀ i j, form L (T i) (T j) ≤ U*form (G x y z) (T i) (T j)) ∧
    Sorted (vals L v τ U) b ∧ greedy b C < lb ∧
    AtControls B (fun M => lb ≤ (L*M).trace) ∧
    NoDirection (Superlevel x y z P L τ)

/-- The largest eigenvalue is tested at 27 metric controls.
The fourth-direction numerator is tested at the three vertices. -/
def CertifiedCut (B : Box) (T : Triangle) (x y z : ℝ) (l m : Vec) (s t : ℝ) :=
  ∃ (R a b : ℝ), 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ R ∧ 0 < a ∧ 0 ≤ b ∧
    AtControls B (fun M => jointEig M l m ≤ R) ∧
    (∀ i j, a ≤ form (G x y z) (T i) (T j)) ∧
    (∀ i, (l ⬝ᵥ T i)^2+(m ⬝ᵥ T i)^2 ≤ b) ∧
    (R+b/a)*(2+2*Real.sqrt (D x y z)) < (s+t)^2

def Finish (B : Box) (T : Triangle) (x y z : ℝ) (v : Vec) :=
  Certificate B T x y z (some v) (Further x y z v) ∨
  ∃ (l m : Vec) (s t : ℝ), CertifiedCut B T x y z l m s t ∧
    Certificate B T x y z (some v) (Side x y z v l s) ∧
    Certificate B T x y z (some v) (Side x y z v m t)

/-- Interval arithmetic must justify each leaf for every point it may
contain. A direct geometric deletion gives a vacuous universal premise. -/
def Leaf (B : Box) (T : Triangle) := ∀ x y z : ℝ, B.has x y z → Domain x y z →
  Certificate B T x y z none (First x y z) ∨
  ∀ v : Vec, Ray T v → Fourth x y z v → Finish B T x y z v

inductive Tree : Box → Triangle → Prop
  | leaf {B T} : Leaf B T → Tree B T
  | splitBox {B T} : (∀ i j k, Tree (B.child i j k) T) → Tree B T
  | splitTri {B T} : (∀ i, Tree B (subtri T i)) → Tree B T

def TreeCover := ∀ i j k, Initial i j k → ∀ a b, Tree (grid i j k) (root a b)

variable {B : Box} {T : Triangle} {x y z s t : ℝ} {v l m : Vec}
  {o : Option Vec} {P : Vec → Prop}

theorem Certificate.sound (h : Certificate B T x y z o P)
    (hb : B.has x y z) (hd : Domain x y z)
    (hv : ∀ u, o=some u → Ray T u ∧ Fourth x y z u) : Separated x y z o P := by
  rcases h with h|⟨L,τ,C,U,lb,b,hc,_,hu,hs,hg,ht,hf⟩
  · exact Or.inl (fun _ hn hp => h.sound hn hp)
  have he (u) (ho : o=some u) : quad L u ≤ U :=
    (hv u ho).1.upper (hv u ho).2.1 (hu u ho)
  obtain ⟨β,hβ⟩ := greedy_limit he hs (by linarith only [hd.caps.1]) hc
  refine Or.inr ⟨L,τ,β,hβ.trans_lt (hg.trans_le (ht.trace_bound hb hd)),?_⟩
  intro u hn hp
  by_contra! hq
  exact hf.sound hn ⟨hp,hq⟩


theorem CertifiedCut.sound (h : CertifiedCut B T x y z l m s t)
    (hb : B.has x y z) (hd : Domain x y z) (hv : Ray T v) (hf : Fourth x y z v) :
    ∃ R, Cut x y z v l m s t R := by
  obtain ⟨R,a,b,hs,ht,hR,ha,hb',hg,hu,hp,he⟩ := h
  exact ⟨R,⟨hs,ht,hR⟩,hg.joint_bound hb hd,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (hv.joint hf.1 ha hb' hu hp)) (by positivity)) he⟩

theorem Finish.sound (h : Finish B T x y z v)
    (hb : B.has x y z) (hd : Domain x y z) (hv : Ray T v) (hf : Fourth x y z v) :
    End x y z v := by
  have hu (u) (ho : some v=some u) : Ray T u ∧ Fourth x y z u := by
    have he := Option.some.inj ho
    exact he ▸ ⟨hv,hf⟩
  rcases h with h|⟨l,m,s,t,hc,hl,hm⟩
  · exact Or.inl (h.sound hb hd hu)
  obtain ⟨R,hR⟩ := hc.sound hb hd hv hf
  exact Or.inr ⟨l,m,s,t,R,hR,hl.sound hb hd hu,hm.sound hb hd hu⟩

theorem Tree.sound (h : Tree B T)
    (hb : B.has x y z) (hd : Domain x y z) (hv : Ray T v) (hf : Fourth x y z v) :
    Separated x y z none (First x y z) ∨ End x y z v := by
  induction h with
  | leaf he =>
    rcases he x y z hb hd with h|h
    · exact Or.inl (h.sound hb hd (by simp))
    exact Or.inr ((h v hv hf).sound hb hd hv hf)
  | splitBox _ ih =>
    obtain ⟨i,j,k,hh⟩ := hb.child
    exact ih i j k hh hv
  | splitTri _ ih =>
    obtain ⟨i,hh⟩ := hv.subdivide
    exact ih i hb hh

theorem TreeCover.cover (h : TreeCover) : Cover := by
  intro i j k hij x y z hb hd
  by_cases h3 : Separated x y z none (First x y z)
  · exact Or.inl h3
  right
  intro v hv
  obtain ⟨p,q,hv'⟩ := roots hv.nonzero
  exact ((h i j k hij p q).sound hb.grid_has hd hv' hv).resolve_left h3

theorem of_tree (h : TreeCover) : Statement := of_cover h.cover
theorem weak_of_tree (h : TreeCover) : WeakStatement := weak_of_cover h.cover

#print axioms Certificate.sound
#print axioms CertifiedCut.sound
#print axioms TreeCover.cover
#print axioms of_tree
#print axioms weak_of_tree
end RA18.Sphere
