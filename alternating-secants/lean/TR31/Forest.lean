module
public import TR31.Opening
public import TR31.NodeCheck

/-!
# Proof trees with checked numerical leaves

A leaf carries a proof of binary independence, so the reduction of the
tree only has to match the columns and check sizes.  The step rule and
the two stationary rules are factored out of the arithmetic checker.
-/

@[expose] public section
namespace TR31.Forest

def Goal (p N s : ℕ) : Prop :=
  min (N.choose p) (s*(p*(N-p)+1)) ≤ secRank p N s

def Prior (p N : ℕ) : Prop := ∀ a n, 3 ≤ a → a ≤ p → 2*a ≤ n → 10 ≤ n → n < N →
    ∀ s, secantDim a n s = expectedDim a n s

structure Rules : Prop where
  valid : ∀ {u : Node}, u.valid → u.Valid
  stationary : ∀ {u : Node}, u.Valid → u.prefixCheck → u.Independent
  numeric : ∀ {u : Node} [NeZero u.n], u.Valid → u.weight ≤ Layered.fast u.n u.a →
    Binary.Independent (min u.a (u.n-u.a)) u.n u.numeric → u.Independent
  split : ∀ {u : Node} {c : Node.Step}, u.Valid → u.splitCheck c →
    (u.left c).Independent → (u.right c).Independent → u.Independent
  dual : ∀ {u : Node}, u.Independent → u.Valid → u.complement.Independent

structure Extra (more : Node → ℕ → Bool) : Prop where
  promote : ∀ {u : Node} {k : ℕ}, (∀ s, secantDim u.a u.n s = expectedDim u.a u.n s) →
    u.Valid → more u k → u.Independent

def basic (_ : Node) (_ : ℕ) := false

theorem plain : Extra basic := ⟨by intro u k _ _ h; simp [basic] at h⟩

inductive Tree where
  | bc
  | pro (k : ℕ)
  | num (p n : ℕ) [hn : NeZero n] (G : List (List ℕ)) (h : Binary.Independent p n G)
  | dual (t : Tree)
  | cut (step : Node.Step) (x y : Tree)

def matchesLeaf (u : Node) (p n : ℕ) (G : List (List ℕ)) : Bool :=
  decide (min u.a (u.n-u.a) = p ∧ u.n=n ∧ u.weight ≤ Layered.fast u.n u.a) &&
    u.numeric == G

def check (more : Node → ℕ → Bool) (p N : ℕ) : Tree → Node → Bool
  | .bc, u => u.valid && u.prefixCheck
  | .pro k, u => u.valid &&
      (decide (3 ≤ u.a ∧ u.a ≤ p ∧ 2*u.a ≤ u.n ∧ 10 ≤ u.n ∧ u.n < N) && more u k)
  | @Tree.num a n _ G _, u => u.valid && matchesLeaf u a n G
  | .dual t, u => u.valid && check more p N t u.complement
  | .cut c x y, u => (u.valid && u.splitCheck c) &&
      (check more p N x (u.left c) && check more p N y (u.right c))

variable {more : Node → ℕ → Bool} {p N s : ℕ}

theorem sound (r : Rules) (e : Extra more) (pr : more ≠ basic → Prior p N)
    {t : Tree} {u : Node} (h : check more p N t u) : u.Valid ∧ u.Independent := by
  induction t generalizing u with
  | bc =>
    simp only [check,Bool.and_eq_true] at h
    exact ⟨r.valid h.1,r.stationary (r.valid h.1) h.2⟩
  | pro k =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hv,⟨ha,hb,hc,hd,he⟩,hs⟩ := h
    have hm : more ≠ basic := by intro h; rw [h] at hs; contradiction
    exact ⟨r.valid hv,e.promote (pr hm _ _ ha hb hc hd he) (r.valid hv) hs⟩
  | @num a n hn G hi =>
    simp only [check,matchesLeaf,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨hv,⟨rfl,rfl,hc⟩,rfl⟩ := h
    exact ⟨r.valid hv,r.numeric (r.valid hv) hc hi⟩
  | dual t ih =>
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨hv,hi⟩ := ih h.2
    have ht := r.valid h.1
    have eq : u.complement.complement=u := by
      have hn : u.a ≤ u.n := ht.2.1.le
      have hlist : (u.extra.map (fun (g,k) => ((Binary.complement u.n g).reverse,k))).map
          (fun (g,k) => ((Binary.complement u.n g).reverse,k)) = u.extra := by
        simp [Function.comp_def,Binary.complement,List.map_reverse,← Nat.xor_assoc]
      unfold Node.complement
      simp only [Nat.sub_sub_self hn,hlist]
    exact ⟨ht,eq ▸ r.dual hi hv⟩
  | cut c x y ihx ihy =>
    simp only [check,Bool.and_eq_true] at h
    exact ⟨r.valid h.1.1,r.split (r.valid h.1.1) h.1.2 (ihx h.2.1).2 (ihy h.2.2).2⟩

def root (more : Node → ℕ → Bool) (p N s A B C : ℕ) (L R : Node) (x y : Tree) : Bool :=
  Opening.accept p N s A B C L R && (check more p N x L && check more p N y R)

theorem prove (r : Rules) (e : Extra more) (pr : more ≠ basic → Prior p N)
    {A B C : ℕ} {L R : Node} {x y : Tree} (h : root more p N s A B C L R x y) :
    Goal p N s := by
  simp only [root,Bool.and_eq_true] at h
  obtain ⟨hl,hL⟩ := sound r e pr h.2.1
  obtain ⟨hr,hR⟩ := sound r e pr h.2.2
  exact Opening.sound h.1 hl hr hL hR

end TR31.Forest
