module
public import RA18.SphereTests
@[expose] public section

/-! A checkable leaf of the dyadic subdivision proof. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def sideI (r : IB) (l : IP) (s : ℤ) :=
  subM (scale (square (exactI s)) (material r)) (crossI (exactV l) (exactV l))

inductive Strategy
  | drop
  | direct (a : Choice)
  | joint (p : Pair) (a b : Choice)

inductive Branch
  | drop
  | direct (a : Choice)
  | patch (g : Strategy)

def finishI (r : IB) (t : IT) : Strategy → Bool
  | .drop => false
  | .direct a => pass r t true (beyond r t) a
  | .joint p a b =>
    let W := beyond r t
    p.ok r t && pass r t true (sideI r p.l p.s::W) a &&
      pass r t true (sideI r p.m p.t::W) b

def patchI (r : IB) (t : IT) (g : Strategy) :=
  decide (0 < (spanI r t).lo) &&
    (!nonemptyPatch r t || impossible (reference r) t || finishI r t g)

def localI (r : IB) (t : IT) : Branch → Bool
  | .drop => false
  | .direct a => pass r t false (reference r) a
  | .patch g => patchI r t g

def checkLeaf (r : IB) (t : IT) (b : Branch) :=
  !alive r || (defined r && localI r t b)

variable {r : IB} {t : IT} {x y z : ℝ} {v : Vec} {g : Strategy} {b : Branch}

lemma Candidate.sides (h : Candidate r t x y z v) (l : IP) (s : ℤ) :
    Rules (Side x y z v (decode l) (val s)) (sideI r l s::beyond r t) := by
  refine Rules.cons ?_ (h.beyond_ok.weaken fun _ hu => hu.1)
  exact ⟨_,Wall.side _ _ _ _ _ _,by simp [sideM,G_symm,outer_sym],
    (h.gram.scale (hold_exact s).square).sub ((exact_vec l).cross (exact_vec l))⟩

theorem finishI_sound (h : Candidate r t x y z v) (hd : defined r=true)
    (hf : finishI r t g=true) : Finish (box r) (triangle t) x y z v := by
  have ho (u) (hvu : some v=some u) : Candidate r t x y z u := Option.some.inj hvu ▸ h
  cases g with
  | drop => contradiction
  | direct a => exact Or.inl (pass_sound (c:=a) h.toWithin hd h.beyond_ok ho hf)
  | joint p a b =>
    simp only [finishI,Bool.and_eq_true] at hf
    exact Or.inr ⟨_,_,_,_,Pair.ok_sound h hd hf.1.1,
      pass_sound (c:=a) h.toWithin hd (h.sides _ _) ho hf.1.2,
      pass_sound (c:=b) h.toWithin hd (h.sides _ _) ho hf.2⟩

theorem patchI_sound (h : Within r x y z) (hd : defined r=true)
    (hp : patchI r t g=true) (hr : Ray (triangle t) v) (hv : Fourth x y z v) :
    Finish (box r) (triangle t) x y z v := by
  simp only [patchI,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hc : Candidate r t x y z v := ⟨h,hr,hv,hp.1⟩
  have he := hp.2
  rw [hc.nonempty hd,h.reference_ok.possible hr hv.2.1] at he
  exact finishI_sound hc hd (by simpa using he)

theorem checkLeaf_sound (he : checkLeaf r t b=true) : Leaf (box r) (triangle t) := by
  intro x y z hb hd
  have h := inside hb hd
  simp only [checkLeaf,h.alive,Bool.not_true,Bool.false_or,Bool.and_eq_true] at he
  cases b with
  | drop => exact absurd he.2 (by simp [localI])
  | direct a => exact Or.inl (pass_sound (c:=a) h he.1 h.reference_ok (by simp) he.2)
  | patch g => exact Or.inr (fun _ hr hv => patchI_sound (g:=g) h he.1 he.2 hr hv)

#print axioms checkLeaf_sound
end RA18.Sphere.Fixed
