module
public import MF25.Gates

/-! A combinatorial bound on the number of gates losing fewer than two parameters. -/
@[expose] public noncomputable section
namespace MF25
open Polynomial
open scoped Classical

def above (D : Finset ℕ) (r : ℕ) := (D.filter fun i => r < i).card

theorem fee_count {D : Finset ℕ} {a : ℕ} (hz : 0 ∈ D) (ha : a ∈ D) (pa : 0 < a) :
    fee D a + 2 + above D a = D.card := by
  have e : D.filter (fun i => ¬ a < i) = insert a (insert 0 (slots D a 0)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, slots]
    grind
  have eq := Finset.card_filter_add_card_filter_not (s:=D) (fun i => a < i)
  rw [e, Finset.card_insert_of_notMem (by simp [slots,pa.ne']),
      Finset.card_insert_of_notMem (by simp [slots])] at eq
  unfold above fee
  omega

theorem above_mono {D E : Finset ℕ} (inc : D ⊆ E) {a b : ℕ} (ab : a ≤ b) :
    above D b ≤ above E a := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hd,gt⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨inc hd,ab.trans_lt gt⟩

theorem above_pos {D : Finset ℕ} {a b : ℕ} (hb : b ∈ D) (gt : a < b) :
    0 < above D a :=
  Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,gt⟩⟩

theorem above_two {D : Finset ℕ} {a b c : ℕ} (hb : b ∈ D) (hc : c ∈ D)
    (ab : a < b) (bc : b < c) : 2 ≤ above D a := by
  have inc : ({b,c} : Finset ℕ) ⊆ D.filter (fun i => a < i) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_filter] at *
    rcases hx with rfl|rfl <;> exact ⟨by assumption,by omega⟩
  simpa [bc.ne,above] using Finset.card_le_card inc

/-- A pair of pivots witnessing growth. -/
def Towers (D : Finset ℕ) (r c : ℕ) : Prop :=
  ∃ x ∈ D, ∃ y ∈ D, y < x ∧ x ≤ r ∧ 2^c ≤ x^2 ∧ (c = 0 ∨ x ≤ 2*y)

theorem Towers.mono {D E : Finset ℕ} {r c : ℕ} (h : Towers D r c) (inc : D ⊆ E) :
    Towers E r c := by
  obtain ⟨x,hx,y,hy,h⟩ := h
  exact ⟨x,inc hx,y,inc hy,h⟩

/-- A gate losing at most one scalar uses the largest pivot and at least
the second largest. In particular no cancellation can hide this increase. -/
theorem near_top {D : Finset ℕ} {a b k : ℕ} (cap : D.card ≤ k+2)
    (hz : 0 ∈ D) (ha : a ∈ D) (hb : b ∈ D) (pa : 0 < a) (pb : 0 < b)
    (cheap : 2*k < fee D a + fee D b + 2) :
    (∀ i ∈ D, i ≤ max a b) ∧ (∀ i ∈ D, ∀ j ∈ D, i < j → i ≤ min a b) := by
  have := fee_count hz ha pa
  have := fee_count hz hb pb
  constructor
  · intro i hi
    by_contra! lt
    have := above_pos hi (show a < i by omega)
    have := above_pos hi (show b < i by omega)
    omega
  · intro i hi j hj ij
    have le1 : i ≤ a := by
      by_contra! lt
      have := above_two hi hj lt ij
      omega
    have le2 : i ≤ b := by
      by_contra! lt
      have := above_two hi hj lt ij
      omega
    omega

def plain (n : ℕ) := n * (n-1)

theorem plain_succ (n : ℕ) : plain (n+1) = plain n + 2*n := by
  cases n <;> simp only [plain, Nat.add_sub_cancel, Nat.mul_zero]; ring

/-- The upper bound uses the actual number of pivots. This allows any
number of redundant gates, including a redundant first gate. -/
structure Account (r k s : ℕ) (D : Finset ℕ) : Prop where
  size : D.card ≤ k+2
  raw : s ≤ plain k
  bound : ∃ c, Towers D r c ∧ s + 2*D.card ≤ plain k + 4 + c + 2*above D r

variable {D E : Finset ℕ} {r k s t a b : ℕ}

theorem Account.start (hr : 1 ≤ r) : Account r 0 0 {0,1} := by
  refine ⟨by decide,by decide,0,⟨1,by simp,0,by simp,by decide,hr,by decide,Or.inl rfl⟩,?_⟩
  simp [plain]

theorem Account.idle (h : Account r k s D) : Account r (k+1) s D := by
  obtain ⟨h1,h2,c,ht,h3⟩ := h
  exact ⟨by omega,by rw [plain_succ]; omega,c,ht,by rw [plain_succ]; omega⟩

theorem Account.paid (h : Account r k s D)
    (inc : D ⊆ E) (card : E.card ≤ D.card + 1) (cost : t + 2 ≤ s + 2*k) :
    Account r (k+1) t E := by
  obtain ⟨h1,h2,c,ht,h3⟩ := h
  have := above_mono inc (le_refl r)
  exact ⟨by omega,by rw [plain_succ]; omega,c,ht.mono inc,by rw [plain_succ]; omega⟩

theorem Account.growing (h : Account r k s D) (hz : 0 ∈ D)
    (ha : a ∈ D) (hb : b ∈ D) (pa : 0 < a) (pb : 0 < b)
    (mx : ∀ i ∈ D, i ≤ max a b) (sc : ∀ i ∈ D, ∀ j ∈ D, i < j → i ≤ min a b)
    (cost : t ≤ s + fee D a + fee D b) : Account r (k+1) t (insert (a+b) D) := by
  obtain ⟨h1,h2,c,ht,h3⟩ := h
  have ca := fee_count hz ha pa
  have cb := fee_count hz hb pb
  have new : a+b ∉ D := fun hm => by have := mx _ hm; omega
  have eq := Finset.card_insert_of_notMem new
  refine ⟨by omega,by rw [plain_succ]; omega,?_⟩
  by_cases low : a+b ≤ r
  · have le := above_mono (Finset.subset_insert (a+b) D) (le_refl r)
    obtain ⟨x,hx,y,hy,yx,_,fx,fy⟩ := ht
    have xm := mx x hx
    have ym := sc y hy x hx yx
    have top : max a b ∈ insert (a+b) D := Finset.mem_insert_of_mem
      (by rcases le_total a b with u|u <;> [rw [max_eq_right u];rw [max_eq_left u]] <;> assumption)
    by_cases e : a = b
    · refine ⟨c+2,⟨a+b,by simp,_,top,by omega,low,?_,Or.inr (by omega)⟩,?_⟩
      · rw [pow_add]
        have := Nat.pow_le_pow_left (show x ≤ a by omega) 2
        subst b; nlinarith
      · rw [plain_succ]; omega
    · have loss : 1 ≤ above D a + above D b := by
        rcases lt_or_gt_of_ne e with lt|gt
        · have := above_pos hb lt; omega
        · have := above_pos ha gt; omega
      refine ⟨c+1,⟨a+b,by simp,_,top,by omega,low,?_,Or.inr (by omega)⟩,?_⟩
      · rw [pow_succ]
        rcases fy with cz|xy
        · subst c; have : 2 ≤ a+b := by omega
          nlinarith
        · have := Nat.pow_le_pow_left (show 3*x ≤ 2*(a+b) by omega) 2
          nlinarith
      · rw [plain_succ]; omega
  · have hi : above (insert (a+b) D) r = above D r + 1 := by
      unfold above
      rw [Finset.filter_insert,ite_eq_left (by omega),Finset.card_insert_of_notMem (by simp [new])]
    refine ⟨c,ht.mono (Finset.subset_insert _ _),?_⟩
    rw [hi,plain_succ]; omega

variable {K : Type} [Field K] [Algebra ℚ K] {V : Space K}

/-- Exhaustion by induction on the actual circuit. -/
theorem Reach.account (h : Reach (K:=K) k V) (hr : 1 ≤ r) :
    ∃ (D : Finset ℕ) (S : Finset K), Frame V D S ∧ Account r k S.card D := by
  induction h with
  | start => exact ⟨_,_,Frame.initial,Account.start hr⟩
  | @step n V base f g hf hg ih =>
    obtain ⟨D,S,F,A⟩ := ih
    by_cases z : f.natDegree = 0 ∨ g.natDegree = 0
    · rw [redundant hf hg z]; exact ⟨D,S,F,A.idle⟩
    have pf : 0 < f.natDegree := by omega
    have pg : 0 < g.natDegree := by omega
    have ha := F.deg _ hf
    have hb := F.deg _ hg
    obtain ⟨T,cost,FT,w,kw,dw,eq⟩ := F.gate hf hg pf pg
    rw [eq]
    by_cases paid : T.card + 2 ≤ S.card + 2*n
    · obtain ⟨E,inc,card,FE⟩ := FT.adjoin_any kw
      exact ⟨E,T,FE,A.paid inc card paid⟩
    obtain ⟨mx,sc⟩ := near_top A.size F.zero ha hb pf pg (by omega)
    have new : w.natDegree ∉ D := fun hm => by have := mx _ hm; omega
    refine ⟨_,_,FT.adjoin_new kw new,?_⟩
    rw [dw]
    exact A.growing F.zero ha hb pf pg mx sc cost

end MF25
