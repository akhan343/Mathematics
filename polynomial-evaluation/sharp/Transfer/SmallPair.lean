module
public import Transfer.SmallGap

/-!
# Joint cost of the two remaining products

Use the Xu–Wang square_cost, mixed_cost and factor-normalization
lemmas directly. Their EndPair hypothesis requires at least ten
multiplications. Only k+1 ≥ 7 is used here, with a strict threshold.
-/
@[expose] public section
namespace MultiplicationBudget.Low
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds KhanSieve
noncomputable section
variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ} {q : Four}
variable {K : Type} [Field K] [CharZero K] {V : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

set_option maxHeartbeats 800000 in
lemma pair_conditions (h : Recorded V D k e s v₀) (unit : (1:K[X]) ∈ V)
    (hf : Clean V f) (hg : Clean V g)
    (hF : Clean (adjoin V (f*g)) F) (hG : Clean (adjoin V (f*g)) G)
    (fresh : F*G ∉ adjoin V (f*g))
    (ok : Choice D f.natDegree g.natDegree z)
    (hit : p ∈ adjoin (adjoin V (f*g)) (F*G)) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (hk : 7 ≤ k+1) (big : (k+1)^2+(k+1)+1 ≤ r)
    (last : Last (insert z D) (k+1) n r F.natDegree G.natDegree x) :
    Closing (insert z D) (k+1) (e+fee D k f.natDegree g.natDegree z) r
      ⟨f.natDegree,g.natDegree,z⟩ F.natDegree G.natDegree := by
  obtain ⟨b',bmem,d,e₀⟩ := split_mem hit
  obtain ⟨w,hw,c,e₁⟩ := split_mem bmem
  rw [e₁,add_assoc] at e₀
  have H (ht : rank (insert z D) z = 0) (hz : r ≤ z)
      (eq : F.natDegree+G.natDegree = z)
      (ha : f.natDegree = F.natDegree) (hb : g.natDegree = G.natDegree)
      (t : ℕ) (kind : (r=z ∧ t=0) ∨ (r<z ∧ F.natDegree = G.natDegree ∧ t=2)) :
      r+(e+fee D k f.natDegree g.natDegree z)+
        rank (insert z D) F.natDegree+rank (insert z D) G.natDegree+(2+t) ≤
        (k+1)^2+2*(k+1)+2 := by
    have Hf := pull_low h.piv ok ht hf hg hF (ha.symm.trans_lt (below_new ok ht ok.left))
    have Hg := pull_low h.piv ok ht hf hg hG (hb.symm.trans_lt (below_new ok ht ok.right))
    have top := top_sum hf hg Hf Hg (new_max_sum ok ht).symm eq (old_degree h.piv ok ht hw) e₀
    have pos := first_lower h.path.track ok (by omega)
    have cost := Cost.full h.field h.piv hw
    rw [←ha,←hb]
    apply h.special ok ht (by nlinarith)
    rcases kind with ⟨hr,rfl⟩|⟨hr,same,rfl⟩
    · have hc : c+d ≠ 0 := by
        rw [←top,←hr,←hd,coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (positive_degree (by omega))
      have cp := mixed_cost (from_clean hf rfl) (from_clean hg rfl)
        (from_clean Hf ha.symm) (from_clean Hg hb.symm) h.field h.piv hc pos
      have := (cost.add cp).bound (r:=r) (by rw [←e₀];exact hi)
      omega
    · have hc := top.symm.trans (coeff_eq_zero_of_natDegree_lt (hd.trans_lt hr))
      have da := same.symm.trans ha.symm
      have cp := square_cost (from_clean hf rfl) (from_clean hg (hb.trans da))
        (from_clean Hf ha.symm) (from_clean Hg da) h.field h.piv hc pos
      have := (cost.add cp).bound (r:=r) (by rw [←e₀];exact hi)
      rw [hb.trans da]
      omega
  constructor
  · intro ht hz
    have h₁ := last.operand
    have h₂ := last.ok.ord
    dsimp only at ht hz ⊢
    have F' := pull_low h.piv ok ht hf hg hF (by omega)
    have G' := pull_low h.piv ok ht hf hg hG (by omega)
    by_contra ne
    have lo : F.natDegree+G.natDegree < z := by
      rcases last.ok.matchTop with he|he
      · have := last.low;omega
      have := rank_zero ht he
      omega
    have high := (natDegree_mul hf.normal.ne_zero hg.normal.ne_zero).trans (new_max_sum ok ht).symm
    have zero : c=0 := by
      by_contra nz
      have ha := natDegree_smul (f*g) nz
      have hb := (natDegree_smul_le d (F*G)).trans_lt (natDegree_mul_le.trans_lt lo)
      have hu := old_degree h.piv ok ht hw
      rw [e₀,←add_assoc,natDegree_add_eq_left_of_natDegree_lt
        (show (d • (F*G)).natDegree < (w+c • (f*g)).natDegree by
          rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega)] at hd
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega)] at hd
      omega
    have hp : p ∈ adjoin V (F*G) := by
      rw [e₀,zero,zero_smul,zero_add]
      exact (adjoin V (F*G)).add_mem (old_mem hw) ((adjoin V (F*G)).smul_mem _ (new_mem _ _))
    have h' := h.budget.advance unit F'.mem G'.mem h₂ (fun mem => fresh (old_mem mem))
    have := h'.upper hp hi
    omega
  · intro ht hz eq ha hb
    have h' := H ht (le_of_eq hz.symm) (eq.trans hz.symm) ha hb 0 (.inl ⟨hz.symm,rfl⟩)
    omega
  · intro ht hr _ eq ha hb same
    exact H ht hr.le eq ha hb 2 (.inr ⟨hr,same,rfl⟩)

lemma clean_exclusion (hist : History b k V)
    (hf : Clean V f) (hg : Clean V g) (ord : g.natDegree ≤ f.natDegree) (old : f*g ∉ V)
    (hF : Clean (adjoin V (f*g)) F) (hG : Clean (adjoin V (f*g)) G)
    (ord' : G.natDegree ≤ F.natDegree) (fresh : F*G ∉ adjoin V (f*g))
    (hit : p ∈ adjoin (adjoin V (f*g)) (F*G)) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (hn : 7 ≤ k+1) (hm : k+1 ≤ 8) (big : (k+1)^2+(k+1)+1 ≤ r) : False := by
  obtain ⟨D,e,s,v,h⟩ := history_path hist
  obtain ⟨z,t,h',ok,cap,hg'⟩ := record_gap h hist hf hg ord old
  have out : p ∉ adjoin V (f*g) := fun mem => by
    have := h'.budget.upper mem hi
    omega
  obtain ⟨x,last⟩ := terminal h'.path.track h'.piv h'.field h'.cost
    (old_mem (unit_mem hist)) hF.mem hG.mem ord' fresh hit out hd hi (by omega)
  have close := pair_conditions h (unit_mem hist) hf hg hF hG fresh ok hit hd hi hn big last
  exact contradiction h.path ok cap last hn hm big close hg'

end
end MultiplicationBudget.Low
