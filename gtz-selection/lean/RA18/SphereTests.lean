module
public import RA18.SphereDual
@[expose] public section

/-! Soundness of linear separation and of the joint metric check. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

inductive Choice
  | empty
  | dual (d : Dual)

def pass (r : IB) (t : IT) (is4 : Bool) (W : List IM) : Choice → Bool
  | .empty => rootsPass W
  | .dual d => d.metricOK r && capOK (d.g is4 r t) (capI r).hi (d.lb r) &&
      rootsPass (d.wallI r :: W)

structure Pair where
  l : IP
  m : IP
  s : ℤ
  t : ℤ

def disc (x y z : I) := square (x-y)+lit 4*square z
def eigI (x y z : I) := half*(x+y+sqrtI (disc x y z))

def Pair.arg (p : Pair) (N : IM) (f : I → I → I → I) :=
  let l := exactV p.l
  let m := exactV p.m
  f (evaluate l N l) (evaluate m N m) (evaluate l N m)

def budget (u : I) := max 0 u.hi
def Pair.R (p : Pair) (r : IB) := budget (controlRange r (fun N => p.arg N eigI))
def Pair.safe (p : Pair) (r : IB) :=
  let R := p.R r
  controlsI r fun N => decide (0 ≤ (p.arg N disc).lo ∧ (p.arg N eigI).hi ≤ R)

def Pair.num (p : Pair) (t : IT) (i : Idx) :=
  square (dot (exactV p.l) (exactV (t i))) + square (dot (exactV p.m) (exactV (t i)))
def Pair.b (p : Pair) (t : IT) := budget (gather3 (p.num t))
def Pair.rhs (p : Pair) (r : IB) (t : IT) :=
  (exactI (p.R r) + exactI (p.b t) * invI (spanI r t)) * (lit 2 + lit 2*sqrtI (delta r))

def Pair.ok (p : Pair) (r : IB) (t : IT) :=
  p.safe r && decide (0 ≤ p.s ∧ 0 ≤ p.t ∧
    (p.rhs r t).hi < (square (exactI p.s+exactI p.t)).lo)

variable {r : IB} {t : IT} {x y z : ℝ} {P : Vec → Prop} {W : List IM} {o : Option Vec}
  {c : Choice} {v : Vec} {p : Pair}

theorem pass_sound (h : Within r x y z) (hd : defined r=true) (hw : Rules P W)
    (ho : ∀ u, o=some u → Candidate r t x y z u) (he : pass r t o.isSome W c=true) :
    Certificate (box r) (triangle t) x y z o P := by
  cases c with
  | empty => exact Or.inl (hw.noDirection he)
  | dual d =>
    simp only [pass,Bool.and_eq_true] at he
    obtain ⟨⟨hm,hc⟩,hn⟩ := he
    have hu := h.cap_upper hd
    obtain ⟨b,hs,hb⟩ := capOK_sound hc (h.hd.caps.1.trans hu.1) hu.2
    rw [d.vals] at hs
    exact Or.inr ⟨d.M,val d.τ,_,_,_,b,hu.1,hu.2,fun u hh => d.upper (ho u hh),
      hs,hb,d.metric_ok hm,(Rules.cons (d.wall h P)
        (hw.weaken fun _ hp => hp.1)).noDirection hn⟩

lemma eig_ok {X Y Z : I} (hx : Holds X x) (hy : Holds Y y) (hz : Holds Z z)
    (hd : 0 ≤ (disc X Y Z).lo) : Holds (eigI X Y Z) (eig x y z) := by
  have h4 : Holds (lit 4) 4 := by simpa using hold_lit 4
  rw [eig,div_eq_inv_mul]
  exact hhalf.mul ((hx.add hy).add ((((hx.sub hy).square).add (h4.mul hz.square)).sqrt hd))

theorem Pair.safe_sound (he : p.safe r=true) :
    AtControls (box r) (fun M => jointEig M (decode p.l) (decode p.m) ≤ val (p.R r)) := by
  dsimp only [Pair.safe] at he
  refine controlsI_sound he (fun N M hf hs ht => ?_)
  simp only [decide_eq_true_eq] at ht
  have hh : Holds (p.arg N eigI) (jointEig M (decode p.l) (decode p.m)) :=
    eig_ok (hf.eval hs (exact_vec _) (exact_vec _)) (hf.eval hs (exact_vec _) (exact_vec _))
      (hf.eval hs (exact_vec _) (exact_vec _)) ht.1
  exact hh.2.trans (val_le.mpr ht.2)

lemma Pair.beta (p : Pair) (t : IT) (i : Idx) :
    (decode p.l ⬝ᵥ triangle t i)^2+(decode p.m ⬝ᵥ triangle t i)^2 ≤ val (p.b t) := by
  have h : Holds (p.num t i) ((decode p.l ⬝ᵥ triangle t i)^2+(decode p.m ⬝ᵥ triangle t i)^2) :=
    ((exact_vec _).dot (exact_vec _)).square.add ((exact_vec _).dot (exact_vec _)).square
  exact (Holds.gather3 (f:=p.num t) (i:=i) h).2.trans (val_le.mpr (le_max_right _ _))

theorem Pair.ok_sound (h : Candidate r t x y z v) (hd : defined r=true)
    (he : p.ok r t=true) :
    CertifiedCut (box r) (triangle t) x y z (decode p.l) (decode p.m) (val p.s) (val p.t) := by
  simp only [Pair.ok,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨hs,h1,h2',hlt⟩ := he
  have hh := (of_decide_eq_true hd).1
  refine ⟨val (p.R r),val (spanI r t).lo,val (p.b t),val_nn.mpr h1,val_nn.mpr h2',
    val_nn.mpr (le_max_left _ _),val_pos.mpr h.norm,val_nn.mpr (le_max_left _ _),
    safe_sound hs,fun i j => (h.span t i j).1,p.beta t,?_⟩
  have hn : Holds (spanI r t) (val (spanI r t).lo) :=
    ⟨le_refl _, (h.span t 0 0).1.trans (h.span t 0 0).2⟩
  have hr := ((hold_exact (p.R r)).add
    (ratio_ok (hold_exact (p.b t)) hn h.norm)).mul (h2.add (h2.mul (h.d.sqrt hh.le)))
  exact hr.2.trans_lt ((val_lt.mpr hlt).trans_le
    (((hold_exact p.s).add (hold_exact p.t)).square.1))

#print axioms pass_sound
#print axioms Pair.ok_sound
end RA18.Sphere.Fixed
