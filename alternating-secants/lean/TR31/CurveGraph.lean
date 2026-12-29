module
public import TR31.CurveEdge
public import TR31.CubeEndpoint

/-!
# Finite graphs of cubic interpolation progressions

An edge goes from the required row to a predecessor of strictly smaller
unmarked dimension. A wrap edge uses a direct starting minor once and
then proves the shifted progression. Graph cycles are therefore harmless.
-/
@[expose] public section
namespace TR31.CubeAnchor.Curve
open TR31.Small (allN allN_iff)

structure Link where
  target : Curve
  pred : ℕ
  wrap : Option ℕ
  seed : ℕ
  first : Plan
  growth : Plan

abbrev Catalog := ℕ → Job

def testLink (C : Catalog) (k n : ℕ) (T : ℕ → Link) (i : ℕ) : Bool :=
  let v := T i
  let j := C v.seed
  let edge (p : Curve) := decide (EdgeOK k p (T v.pred).target j
    (amount C v.first) (amount C v.growth))
  decide (v.pred < n) &&
    planOK C k j.r j.f j.y v.first &&
    planOK C k j.r j.f j.y v.growth &&
    match v.wrap with
    | none => edge v.target
    | some a => StartOK k v.target (C a) && edge (v.target.next k)

def testEndpoint (T : ℕ → Link) (I : ℕ → Bool → ℕ) (k n j : ℕ) (hi : Bool) : Bool :=
  decide (I j hi < n) && decide ((T (I j hi)).target = endpoint k (j+j0 k) hi)

def testAll (T : ℕ → Link) (I : ℕ → Bool → ℕ) (k n : ℕ) : Bool :=
  allN (fun j => testEndpoint T I k n j false && testEndpoint T I k n j true) (9*k)

theorem local_step {C : Catalog} {T : ℕ → Link} {k n i : ℕ} (hk : 0 < k)
    (hj : ∀ a, (C a).checked) (test : testLink C k n T i) (t : ℕ)
    (ih : ∀ j, j < n → ∀ s, (T j).target.M k s < (T i).target.M k t →
      (T j).target.Holds k s) : (T i).target.Holds k t := by
  have lift (p : Curve) (s : ℕ) (hm : p.M k s = (T i).target.M k t)
      (hn : (T i).pred < n)
      (h₁ : planOK C k (C (T i).seed).r (C (T i).seed).f
        (C (T i).seed).y (T i).first)
      (h₂ : planOK C k (C (T i).seed).r (C (T i).seed).f
        (C (T i).seed).y (T i).growth)
      (h : EdgeOK k p (T (T i).pred).target (C (T i).seed)
        (amount C (T i).first) (amount C (T i).growth)) :
      p.Holds k s := by
    apply h.lift (hj _) (amount_pump hj _ h₁) (amount_pump hj _ h₂) s
    apply ih _ hn
    rw [← hm]
    obtain ⟨_,_,hr,_,_,he,_⟩ := h
    unfold M
    omega
  simp only [testLink, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨⟨⟨hn,ha⟩,hb⟩,hw⟩ := test
  split at hw
  · exact lift _ t rfl hn ha hb (of_decide_eq_true hw)
  · rw [Bool.and_eq_true] at hw
    cases t with
    | zero => exact start_valid hk (hj _) hw.1
    | succ t =>
      apply ((T i).target.next_holds k t).mp
      apply lift _ t _ hn ha hb (of_decide_eq_true hw.2)
      simp only [next,M]
      ring

theorem graph_holds {C : Catalog} {T : ℕ → Link} {k n : ℕ} (hk : 0 < k)
    (hC : ∀ a, (C a).checked) (test : allN (testLink C k n T) n)
    (i : ℕ) (hi : i < n) (t : ℕ) : (T i).target.Holds k t := by
  generalize he : (T i).target.M k t = m
  induction m using Nat.strong_induction_on generalizing i t with
  | ind m ih =>
    apply local_step hk hC ((allN_iff _ _).mp test ⟨i,hi⟩)
    intro j hj s hlt
    exact ih _ (hlt.trans_eq he) j hj s rfl

theorem graph_endpoints {C : Catalog} {T : ℕ → Link} {I : ℕ → Bool → ℕ} {k n : ℕ}
    (hk : 0 < k) (hC : ∀ a, (C a).checked) (test : allN (testLink C k n T) n) (he : testAll T I k n)
    (j : ℕ) (hj : j0 k ≤ j) (hj' : j < j0 k + 9*k) (hi : Bool) (t : ℕ) :
    (endpoint k j hi).Holds k t := by
  obtain ⟨l,rfl⟩ : ∃ l, j = l+j0 k := ⟨j-j0 k,by omega⟩
  have hl : l < 9*k := by omega
  have a := (allN_iff _ _).mp he ⟨l,hl⟩
  have b : testEndpoint T I k n l hi := by
    cases hi
    · exact (Bool.and_eq_true_iff.mp a).1
    · exact (Bool.and_eq_true_iff.mp a).2
  simp only [testEndpoint,Bool.and_eq_true,decide_eq_true_eq] at b
  rw [← b.2]
  exact graph_holds hk hC test _ b.1 t

theorem graph_classification {C : Catalog} {T : ℕ → Link} {I : ℕ → Bool → ℕ} {k n : ℕ}
    (base : Bases) (hk : 4 ≤ k)
    (hC : ∀ a, (C a).checked) (test : allN (testLink C k n T) n) (he : testAll T I k n)
    (j : ℕ) (hj : j0 k ≤ j) (s : ℕ) :
    secantDim 3 (9*j+5+k) s = expectedDim 3 (9*j+5+k) s :=
  endpoints base k hk (graph_endpoints (by omega) hC test he) j hj s

end TR31.CubeAnchor.Curve
