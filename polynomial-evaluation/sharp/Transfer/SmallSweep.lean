module
public import Transfer.SmallWindow

/-!
# Exhausting the narrowed four-pivot search

Adapt the Xu–Wang KhanSieve transitions and terminal tests. A single
additional gap check is applied at the penultimate multiplication.
All twelve searches are reduced in the kernel.
-/
@[expose] public section
namespace MultiplicationBudget.Low
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds KhanSieve
noncomputable section
variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ} {q : Four} {p : Move}

/-- A repeated product of the second largest degree with itself
cannot drop into the open gap (y+v,y+u) above 2u. -/
def compatible (q : Four) (p : Move) :=
  p.a = q.y → p.b = q.y → q.x = 2*q.y →
    p.z ≤ 2*q.u ∨ p.z ≤ q.y+q.v ∨ p.z = q.y+q.u

instance (q : Four) (p : Move) : Decidable (compatible q p) := by
  unfold compatible;infer_instance

def dispatch (n k m : ℕ) (q : Four) (p : Move) (d : ℕ) : Bool :=
  let e := m + max d (gapFee k q p.z)
  let w := addRow q p.z
  if e ≤ n+1 ∧ narrow n n e w.x ∧ compatible q p then
    testAt n e 1 w p && testAt n e 2 w p
  else true

def scan (n : ℕ) : ℕ → ℕ → ℕ → Four → Bool
  | 0,k,m,q =>
    if m ≤ n+1 ∧ narrow n k m q.x then branchTest n k m q (dispatch n k m q) else true
  | j+1,k,m,q =>
    if m ≤ n+1 ∧ narrow n k m q.x then
      branchTest n k m q (fun p d =>
        scan n j (k+1) (m + max d (gapFee k q p.z)) (addRow q p.z) )
    else true

def certified (n k : ℕ) (D : Finset ℕ) (e : ℕ) :=
  ∃ q, Shape D q ∧ ∃ m ≤ e, scan n (n-1-k) k m q = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
lemma start (tr : Track D 3 e) (hn : 7 ≤ n) (hm : n ≤ 8) :
    certified n 3 D e := by
  rcases after_three tr with ⟨rfl,h₀⟩|⟨rfl,h₁⟩|⟨rfl,h₂⟩|⟨rfl,h₃⟩|⟨rfl,h₄⟩|⟨rfl,h₅⟩
  · refine ⟨_,shape0,2,h₀,?_⟩
    interval_cases n <;> decide +kernel
  · refine ⟨_,shape1,3,h₁,?_⟩
    interval_cases n <;> decide +kernel
  · refine ⟨_,shape2,4,h₂,?_⟩
    interval_cases n <;> decide +kernel
  · refine ⟨_,shape3,4,h₃,?_⟩
    interval_cases n <;> decide +kernel
  · refine ⟨_,shape4,5,h₄,?_⟩
    interval_cases n <;> decide +kernel
  · refine ⟨_,shape5,5,h₅,?_⟩
    interval_cases n <;> decide +kernel

theorem scanned (h : Path D k e p) (hn : 7 ≤ n) (hm : n ≤ 8)
    (hk : 3 ≤ k) (hu : k < n) (he : e ≤ n+1)
    (hw : ∀ j ∈ D, narrow n k e j) : certified n k D e := by
  induction h with
  | start => omega
  | @step D k e a b z p h ok cap ih =>
    by_cases low : k+1 = 3
    · have tr := h.track.step ok
      rw [low] at tr ⊢
      exact start tr hn hm
    have hp := fun j hj => narrow.back h.track ok hw (x:=j) hj
    obtain ⟨q,hq,m,hl,hc⟩ := ih (by omega) (by omega) (by omega) hp
    have hf := fee_cap h.track (by omega) hn hm (fun j hj => hw j (Finset.mem_insert_of_mem hj))
    have hi := new_high h.track hq ok hf
    have he' : m ≤ n+1 ∧ narrow n k m q.x := ⟨by omega,(hp _ hq.x).mono hl⟩
    rw [show n-1-k = (n-1-(k+1))+1 by omega,scan,ite_eq_left he'] at hc
    have hh := (hw _ (Finset.mem_insert_of_mem hq.x)).wide hn hm
    obtain ⟨t,ht,hs⟩ := branch_pass h.track hq ok cap hf
      (hh.mono le_rfl (Nat.add_le_add_right hl _)) hc
    exact ⟨_,hq.insert ok.fresh hi,_,Nat.add_le_add hl (max_le ht (gap_le h.track hq ok hi)),hs⟩

/-- Both possible excesses are screened by the terminal test. -/
lemma finish (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 7 ≤ n) (hm : n ≤ 8) (hr : n^2+n+1 ≤ r)
    (h : Shape D q) (he : Closing D n e r p a b) (hk : k ≤ e)
    (hc : testAt n k 1 q p && testAt n k 2 q p = true) : False := by
  obtain ⟨t,hr'⟩ := Nat.exists_eq_add_of_le (show n^2+n ≤ r by omega)
  obtain ⟨hi,ht⟩ := terminal_cap tr last hn hm hr' (by omega)
  have ho := last.ok.ord
  have hu := rank_le (D:=D) ho
  have ha := last.operand
  have ha' := rank_le (D:=D) ha
  have hx : testAt n k t q p = true := by
    rw [Bool.and_eq_true] at hc
    rcases (show t=1 ∨ t=2 by omega) with rfl|rfl
    · exact hc.1
    exact hc.2
  have hy := four_true (h.find last.ok.right hi)
    (four_true (h.find last.ok.left (by omega)) hx)
  have hp : possible q p n k t a b := by
    have hb := pay_extra last he h
    unfold possible
    dsimp only
    rw [←hr']
    refine ⟨ho,ha,by omega,?_,?_,?_,?_,?_⟩
    · by_cases hm : a+b ≤ r
      · exact Or.inl hm
      have := last.low
      have := rank_le (D:=D) (show r ≤ a+b by omega)
      exact Or.inr (h.find (last.ok.matchTop.resolve_left (by omega)) (by omega))
    · by_cases hm : r ≤ a+b
      · exact Or.inl hm
      have := last.ok.le
      exact Or.inr (h.find ((Finset.mem_insert.mp last.read).resolve_left (by omega)) (by omega))
    · by_cases hz : p.z = q.x
      · rcases le_or_gt q.x r with hl|hl
        · exact Or.inr (Or.inl hl)
        exact Or.inr (Or.inr ((he.drop (hz.symm ▸ h.rx) (by omega)).trans hz))
      exact Or.inl hz
    · have := last.major
      have := h.above a
      have := h.above (r-a)
      omega
    · have := last.minor
      have := h.above b
      have := h.above (r-b)
      omega
  simp only [hp,decide_true,Bool.not_true,Bool.false_eq_true] at hy

lemma contradiction (path : Path D k e p) (ok : Choice D x y u) (cap : RepeatBound D x y u)
    (last : Last (insert u D) (k+1) (e + fee D k x y u) r a b z)
    (hn : 7 ≤ k+1) (hm : k+1 ≤ 8) (hr : (k+1)^2+(k+1)+1 ≤ r)
    (he : Closing (insert u D) (k+1) (e + fee D k x y u) r ⟨x,y,u⟩ a b)
    (hg : ∀ q, Shape D q → compatible q ⟨x,y,u⟩) : False := by
  have tr := path.track
  have tr' := tr.step ok
  have hw := terminal_narrow tr' last hn hr
  have hp := fun j hj => narrow.back tr ok hw (x:=j) hj
  have ht := last.total
  obtain ⟨q,hq,m,hl,hc⟩ := scanned path hn hm (by omega) (by omega) (by omega) hp
  have hf := fee_cap tr (by omega) hn hm (fun j hj => hw j (Finset.mem_insert_of_mem hj))
  have hi := new_high tr hq ok hf
  have he' : m ≤ k+1+1 ∧ narrow (k+1) k m q.x := ⟨by omega,(hp _ hq.x).mono hl⟩
  rw [show k+1-1-k=0 by omega,scan,ite_eq_left he'] at hc
  have hh := (hw _ (Finset.mem_insert_of_mem hq.x)).wide hn hm
  obtain ⟨t,ht,hs⟩ := branch_pass tr hq ok cap hf (hh.mono le_rfl (Nat.add_le_add_right hl _)) hc
  have le := Nat.add_le_add hl (max_le ht (gap_le tr hq ok hi))
  have hq' := hq.insert ok.fresh hi
  have ht := last.total
  have ok' : m + max t (gapFee k q u) ≤ k+1+1 ∧
      narrow (k+1) (k+1) (m + max t (gapFee k q u)) (addRow q u).x ∧
      compatible q ⟨x,y,u⟩ := ⟨by omega,(hw _ hq'.x).mono le,hg q hq⟩
  unfold dispatch at hs
  dsimp only at hs
  rw [ite_eq_left ok'] at hs
  exact finish tr' last hn hm hr hq' he le hs

end
end MultiplicationBudget.Low
