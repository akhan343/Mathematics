module
public import TR31.MixedDelete
public import TR31.Reduction

/-!
# An arithmetic interface to mixed quartic interpolation

A pool contains three-block seeds, and four-block minors with variable
last width. A derivation is a sequence of count operations, with no
ambient dimension or rank hypothesis on the output. The count schedules
and the pool checks are explicit hypotheses of the reduction below.
-/

@[expose] public section
namespace TR31.Mixed
open Quartic (cuts cuts_mono)
open Split (InBlock)

theorem W.reindex {h n u : ℕ} {a : Counts} {e e' : ℕ → ℕ}
    (hx : W e h n a u) (he : ∀ t, t ≤ h → e t = e' t) :
    W e' h n a u := by
  have eq (t : ℕ) (ht : t ≤ h) (i : ℕ) : InBlock e' t i ↔ InBlock e t i := by
    simp only [InBlock, he t ht, he (t-1) (by omega)]
  obtain ⟨r,c,hr,hc,x,hd⟩ := hx
  refine ⟨r,c,?_,?_,x,?_⟩
  · intro i
    refine ⟨(hr i).1,(hr i).2.1,fun t ht hu => ?_⟩
    obtain ⟨j,hj⟩ := (hr i).2.2 t ht hu
    exact ⟨j,(eq t hu _).mpr hj⟩
  · intro j
    obtain ⟨ht,hj,hi,hb,hq,hv⟩ := hc j
    refine ⟨ht,hj,hi,fun hne => (eq _ ht _).mpr (hb hne),hq,fun hq' => ?_⟩
    obtain ⟨hh,hne,hl⟩ := hv hq'
    exact ⟨hh,hne,fun h' => ⟨(hl h').1,(eq 1 hh _).mpr (hl h').2⟩⟩
  · suffices mat e' x r c = mat e x r c by rwa [this]
    ext i j
    change entry e' x (r i) (c j) = entry e x (r i) (c j)
    unfold entry
    congr 1
    ext k l
    by_cases hq : (c j).q = 2
    · have hh := ((hc j).2.2.2.2.2 hq).1
      simp only [Matrix.of_apply,eq _ (hc j).1,eq 1 hh]
    · simp only [Matrix.of_apply,eq _ (hc j).1,hq,false_and]

def ends (w t : ℕ) : ℕ := if t ≤ 3 then 8*t else 24+w

theorem ends_mono (w : ℕ) : Monotone (ends w) := by
  intro a b hab
  unfold ends
  split_ifs <;> omega

structure Node where
  counts : Counts
  order : ℕ

def Node.valid (h n : ℕ) (a : Node) := W cuts h n a.counts a.order

structure Pool where
  seeds : List (ℕ × Node)
  packets : List (ℕ × Node)

structure Pool.Checked (P : Pool) : Prop where
  seeds : ∀ n a, (n,a) ∈ P.seeds → Node.valid 3 n a
  packets : ∀ k b, (k,b) ∈ P.packets → W (ends k) 4 (24+k) b.counts b.order

/-- The only allowed operations on the three-block systems. In particular
each packet must reproduce *all* free trace counts in its fourth tag. -/
inductive Derive (P : Pool) : ℕ → Node → Prop
  | seed {n a} (ha : (n,a) ∈ P.seeds) : Derive P n a
  | pad {n m a b} (ha : Derive P n a) (hn : n ≤ m)
      (hc : ∀ t, t ≤ 3 → ∀ q, a.counts t q ≤ b.counts t q)
      (hu : b.order ≤ a.order) : Derive P m b
  | prune {n a b} (ha : Derive P n a) (t : ℕ) (q : Fin 3) (δ : ℕ) (ht : 0 < t)
      (hc : ∀ i, i ≤ 3 → ∀ r, a.counts i r ≤ b.counts i r +
        if i = t ∧ r = q then δ else 0)
      (hu : b.order + 8*slots q*δ ≤ a.order) : Derive P n b
  | append {n a k b} (ha : Derive P n a) (hn : 24 ≤ n)
      (hb : (k,b) ∈ P.packets) (he : ∀ q, b.counts 4 q = a.counts 0 q) :
      Derive P (n+k) ⟨fun i q => a.counts i q+b.counts i q,a.order+b.order⟩

theorem Derive.sound {P : Pool} (hp : P.Checked) {n a} (hd : Derive P n a) :
    Node.valid 3 n a := by
  induction hd with
  | seed h => exact hp.seeds _ _ h
  | pad _ hn hc hu ih => exact (W.extend ih hn hc).down hu
  | prune _ t q δ ht hc hu ih =>
    have e : cuts t ≤ cuts (t-1)+8 := by unfold cuts; omega
    exact (W.delete ih t q 8 δ ht e hc).down (by omega)
  | @append n a k b _ hn hb he ih =>
    have A : W (ends k) 3 n a.counts a.order :=
      W.reindex ih (by intro i hi; simp [cuts,ends,hi])
    have B := (hp.packets k b hb).extend (a' := b.counts)
      (show 24+k ≤ n+k by omega) (by intros; exact le_rfl)
    have F := glue (h := 3) (k := k) (ends_mono k) rfl (by simp [ends])
      (Or.inl (by decide)) he A B
    exact F.reindex (by intro i hi; simp [cuts,ends,hi])

/-- The relation needed at both intermediate levels. -/
structure Join (h : ℕ) (a b c : Node) : Prop where
  newTag : ∀ q, b.counts (h+1) q = a.counts 0 q
  oldTags : ∀ t, t ≤ h → ∀ q, a.counts t q + b.counts t q ≤ c.counts t q
  order : c.order ≤ a.order + b.order

theorem Join.valid {h n : ℕ} {a b c : Node} (j : Join h a b c) (hh : 0 < h)
    (A : Node.valid h n a) (B : Node.valid (h+1) (n+8) b) : Node.valid h (n+8) c := by
  have g := glue (h := h) (k := 8) cuts_mono rfl (by simp [cuts,Nat.mul_add])
    (Or.inl hh) j.newTag A B
  exact (g.extend le_rfl j.oldTags).down j.order

/-- Branch 0 is the square auxiliary. Branches 1 and 2 are the lower
and upper ordinary targets. Branch 3 is a second square auxiliary. -/
structure Schedule where
  f : ℕ → ℕ
  c : ℕ → ℕ
  x : ℕ → Bool → ℕ
  one : ℕ → Fin 3 → Node
  two : ℕ → Fin 4 → Node
  three : ℕ → Fin 4 → Node

def side (hi : Bool) : Fin 3 := if hi then 2 else 1

def Schedule.points (g : Schedule) (m : ℕ) (hi : Bool) :=
  g.f m + g.c m + g.x m hi

structure Schedule.CountCheck (g : Schedule) (P : Pool) : Prop where
  bottom : ∀ m, 8 ≤ m → ∀ hi, (g.one (m+8) (side hi)).counts =
    residualCounts (g.f m) (g.c m) (g.x m hi)
  adjacent : ∀ m, 8 ≤ m → g.points m true ≤ g.points m false + 1
  low : ∀ m, 8 ≤ m → g.points m false * (4 * (m+8-4)+1) ≤
    m.choose 4 + (g.one (m+8) (side false)).order
  high : ∀ m, 8 ≤ m → (m+8).choose 4 ≤ m.choose 4 + (g.one (m+8) (side true)).order
  first : ∀ n, 16 ≤ n → ∀ i, Join 1 (g.one n 0) (g.two (n+8) i.castSucc) (g.one (n+8) i)
  second : ∀ n, 24 ≤ n → ∀ i, Join 2 (g.two n 3) (g.three (n+8) i) (g.two (n+8) i)
  third : ∀ n, 32 ≤ n → ∀ i, Derive P n (g.three n i)

structure Schedule.Bases (g : Schedule) : Prop where
  first : ∀ n, 16 ≤ n → n < 24 → ∀ i, Node.valid 1 n (g.one n i)
  second : ∀ n, 24 ≤ n → n < 32 → ∀ i, Node.valid 2 n (g.two n i)

variable {g : Schedule} {P : Pool}

theorem Schedule.all_two (hp : P.Checked) (hb : g.Bases) (hc : g.CountCheck P)
    (n : ℕ) (hn : 24 ≤ n) (i : Fin 4) : Node.valid 2 n (g.two n i) := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases h : n < 32
    · exact hb.second n hn h i
    obtain ⟨m,rfl⟩ : ∃ m, n=m+8 := ⟨n-8,by omega⟩
    exact (hc.second m (by omega) i).valid (by decide) (ih m (by omega) (by omega) 3)
      ((hc.third _ (by omega) i).sound hp)

theorem Schedule.all_one (hp : P.Checked) (hb : g.Bases) (hc : g.CountCheck P)
    (n : ℕ) (hn : 16 ≤ n) (i : Fin 3) : Node.valid 1 n (g.one n i) := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases h : n < 24
    · exact hb.first n hn h i
    obtain ⟨m,rfl⟩ : ∃ m, n=m+8 := ⟨n-8,by omega⟩
    exact (hc.first m (by omega) i).valid (by decide) (ih m (by omega) (by omega) 0)
      (all_two hp hb hc _ (by omega) i.castSucc)

/-- Mixed interpolation implies the exact statement on Krull dimensions
above the first ordinary strip. The count checks and finite minors are
hypotheses, not extra axioms. -/
theorem Schedule.classification (hp : P.Checked) (hb : g.Bases) (hc : g.CountCheck P)
    (trace : ∀ m, 8 ≤ m → W cuts 0 m (traceCounts (g.f m) (g.c m)) (m.choose 4))
    (n s : ℕ) (hn : 16 ≤ n) : secantDim 4 n s = expectedDim 4 n s := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+8 := ⟨n-8,by omega⟩
  have hm : 8 ≤ m := by omega
  have rank (hi : Bool) : m.choose 4 + (g.one (m+8) (side hi)).order ≤
      secRank 4 (m+8) (g.points m hi) := by
    have U := all_one hp hb hc (m+8) hn (side hi)
    unfold Node.valid at U
    rw [hc.bottom m hm hi] at U
    exact Split.W.lower (glue_first (k := 8) cuts_mono rfl rfl (trace m hm) U)
  have lo := (hc.low m hm).trans (rank false)
  have hi := (hc.high m hm).trans (rank true)
  have hi' := hi.trans (secRank_mono 4 (m+8) (hc.adjacent m hm))
  rw [secantDim_eq_secRank]
  exact_mod_cast of_endpoints 4 _ _ (secRank_one 4 _ (by decide) (by omega)).le lo hi' s

end TR31.Mixed
