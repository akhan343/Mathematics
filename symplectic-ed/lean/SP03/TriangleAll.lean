module
public import SP03.TriangleWide

/-! The chart where all twelve coordinates are nonzero. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


def fourTab {A : Type} (a b c d : A) (j : C) : A :=
  if j.1=0 then (if j.2=0 then a else b) else (if j.2=0 then c else d)
def big {A : Type} (a b c d e f g h i j k l m n o p q r s t u v : A) : Z (C×C) → A :=
  Sum.elim (six a b c d e f) (fun z => fourTab (fourTab g h i j) (fourTab k l m n)
    (fourTab o p q r) (fourTab s t u v) z.1 z.2)

def allConfig : Config C where
  g := (0,1)
  lab _ := id
  idx := id
  row := big (.inl 0) (.inl 1)
    (.inr (0,(0,0),0))
    (.inr (0,(0,0),1))
    (.inr (0,(0,0),2))
    (.inr (0,(0,1),0))
    (.inr (0,(0,1),1))
    (.inr (0,(0,1),2))
    (.inr (0,(1,0),0))
    (.inr (0,(1,0),1))
    (.inr (0,(1,0),2))
    (.inr (0,(1,1),0))
    (.inr (0,(1,1),1))
    (.inr (0,(1,1),2))
    (.inr (1,(0,0),0))
    (.inr (1,(0,0),1))
    (.inr (1,(0,0),2))
    (.inr (1,(0,1),0))
    (.inr (1,(0,1),1))
    (.inr (1,(0,1),2))
    (.inr (1,(1,0),0))
    (.inr (1,(1,0),1))
  left _ _ := rfl
  law _ _ _ := rfl
  two := by decide

def allC (c : J → K) : Config.Factors C K := fun i j => c (i,j.1)
def allData := allConfig.data sample (allC fun i => invPairs i j0)
theorem allGood : good allConfig.chart := by
  intro i m _
  exact decide_eq_true rfl

theorem on_full {x} (t : full x) : allConfig.on x := fun e a => ⟨fun _ => rfl, fun _ => t e a⟩
theorem all_rule (s : Place) :
    ∃ c : Config.Factors C ℂ, Fits s (allConfig.data s.d c) allData ∧
    ∀ X, critical (diagonal s.d) X → allConfig.rule (coord s.d X) c := by
  obtain ⟨c,w,_,h⟩ := twins s
  have v : ∀ j, invPairs j j0≠0 := by decide
  refine ⟨fun i j => c (i,j.1), allConfig.fits (fun i j => w (i,j.1)) (fun i j => v (i,j.1)),?_⟩
  intro X t e a
  have r := h X t (e,a.1)
  obtain ⟨i,j⟩ := a
  rcases bits j with rfl|rfl
  · rw [show ((i,0):C)+allConfig.g=(i,1) by clear r; revert i; decide]; exact r
  · rw [show ((i,1):C)+allConfig.g=(i,0) by clear r; revert i; decide,mul_comm]; exact r

def sign4 (x : Xs ℂ) := (sbit (x 0 (0,0)),sbit (x 0 (0,1)),sbit (x 0 (1,0)),sbit (x 1 (0,0)))

theorem all_same {c : Config.Factors C ℂ} {x y} (t : full x) (v : full y)
    (b : allConfig.rule x c) (f : allConfig.rule y c)
    (e : allConfig.tri x=allConfig.tri y) (z : sign4 x=sign4 y) : x=y := by
  have h := Config.sq_eq (on_full t) (on_full v) b f e
  have a := Series.Gauge.Slice.Four.decode (h 0 (0,0)) (Prod.mk.inj z).1
  have k := (Prod.mk.inj z).2
  have m := Series.Gauge.Slice.Four.decode (h 0 (0,1)) (Prod.mk.inj k).1
  have j := (Prod.mk.inj k).2
  have n := Series.Gauge.Slice.Four.decode (h 0 (1,0)) (Prod.mk.inj j).1
  have p := Series.Gauge.Slice.Four.decode (h 1 (0,0)) (Prod.mk.inj j).2
  apply Config.unique (on_full t) (on_full v) e _ p
  intro i
  rcases cols i with rfl|rfl|rfl|rfl
  · exact a
  · exact m
  · exact n
  · have r := b 0 (1,0)
    have u : allConfig.norm x=allConfig.norm y := congrArg₂ (· * ·) a m
    rw [u,n,← f] at r
    exact mul_left_cancel₀ ((on_full v).nz _ _) r

theorem sub_count {s : Place} {P Q : Xs ℂ → Prop} {n : ℕ}
    (h : ∀ X, critical (diagonal s.d) X → P (coord s.d X) → Q (coord s.d X))
    (b : Nat.card (Part s Q) ≤ n) : Nat.card (Part s P) ≤ n := by
  let := Census.finite_diag (by decide) s.indep
  let f (x : Part s P) : Part s Q := ⟨x.val,h _ x.val.val.property x.property⟩
  exact (Nat.card_le_card_of_injective f fun _ _ e => Subtype.ext (congrArg (fun t : Part s Q => t.val) e)).trans b

end SP03.Triple.Triangle
