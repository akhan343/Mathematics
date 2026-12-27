module
public import Transfer.SmallSweep

/-!
# A leading-term gap for a second doubled product

For four highest pivots x > y > u > v, suppose x = 2y. Subtracting
two monic products of bidegree (y,y) leaves a multiple of a fixed
monic degree-y factor, plus a term of degree at most 2u. This gives
the penultimate test used in SmallSweep, even under cancellation.
-/
@[expose] public section
namespace MultiplicationBudget.Low
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds KhanSieve
noncomputable section
variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ} {q : Four}
variable {K : Type} [Field K] [CharZero K] {V : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

omit [CharZero K] in
lemma gap_repeated (hist : History b k V) (piv : Pivots V D)
    (hf : Clean V f) (hg : Clean V g) (out : f*g ∉ V) (hw : w ∈ V)
    (hz : (f*g-w).natDegree ∉ D) (h : Shape D q) :
    compatible q ⟨f.natDegree,g.natDegree,(f*g-w).natDegree⟩ := by
  unfold compatible
  dsimp only
  intro ha hb hd
  have bound := repeat_bound hist piv hf hg out hw hz q h ha hb hd
  obtain ⟨A,hA,B,hB,monA,monB,dA,dB,hAB⟩ := high_witness hist piv h hd
  have leftD := low_diff piv h hf hA monA ha dA
  have rightD := low_diff piv h hg hB monB hb dB
  have otherD := low_diff piv h hg hA monA hb dA
  let L := (f-A) + (g-B)
  have hL : L ∈ V := V.add_mem (V.sub_mem hf.mem hA) (V.sub_mem hg.mem hB)
  have dl : L.natDegree ≤ q.u := (natDegree_add_le ..).trans (max_le leftD rightD)
  have dl' : L.natDegree = q.u ∨ L.natDegree ≤ q.v := by
    by_cases hh : L = 0
    · exact Or.inr (by rw [hh,natDegree_zero];omega)
    have hm := piv.mem hL hh
    have hu := h.ru
    have hv := h.rv
    by_contra! bad
    have := rank_lt (show L.natDegree < q.u by omega) h.u
    have := rank_lt bad.2 hm
    omega
  let R := (f-A)*(g-A)
  have dr : R.natDegree ≤ 2*q.u := natDegree_mul_le.trans (by omega)
  have id : f*g-A*B = A*L+R := by unfold L R;ring
  have ml : (A*L).natDegree ≤ q.y+q.u := natDegree_mul_le.trans (by omega)
  have ho := h.order
  have high : (f*g-A*B).natDegree < q.x := by
    rw [id]
    exact (natDegree_add_le ..).trans_lt (by omega)
  have small : (A*B-w).natDegree ≤ q.y := by
    by_cases hh : A*B-w = 0
    · rw [hh,natDegree_zero];omega
    have hm := piv.mem (V.sub_mem hAB hw) hh
    by_contra! too_high
    have dx := h.unique_high hm too_high
    rw [show A*B-w = (f*g-w)-(f*g-A*B) by ring] at dx
    have := natDegree_sub_le (f*g-w) (f*g-A*B)
    omega
  rw [show f*g-w=A*L+(R+(A*B-w)) by unfold L R;ring]
  have tail : (R+(A*B-w)).natDegree ≤ max (2*q.u) q.y :=
    (natDegree_add_le ..).trans (max_le_max dr small)
  by_cases hl : (A*L).natDegree ≤ max (2*q.u) (q.y+q.v)
  · have := natDegree_add_le (A*L) (R+(A*B-w))
    omega
  right;right
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
  have nz : L ≠ 0 := by intro zero;rw [zero,mul_zero,natDegree_zero] at hl;omega
  rw [natDegree_mul monA.ne_zero nz,dA] at hl ⊢
  omega

/-- Preserve the extra gap condition when charging the penultimate gate.
The algebraic recording is the same as Xu–Wang's Recorded.next. -/
lemma record_gap (h : Recorded V D k e s v₀) (hist : History b k V)
    (hf : Clean V f) (hg : Clean V g) (ord : g.natDegree ≤ f.natDegree)
    (out : f*g ∉ V) :
    ∃ z t, Recorded (adjoin V (f*g)) (insert z D) (k+1)
      (e + fee D k f.natDegree g.natDegree z) t ⟨f.natDegree,g.natDegree,z⟩ ∧
      Choice D f.natDegree g.natDegree z ∧
      RepeatBound D f.natDegree g.natDegree z ∧
      ∀ q, Shape D q → compatible q ⟨f.natDegree,g.natDegree,z⟩ := by
  obtain ⟨w,u,hw,hz,le,mon,eu,ez,rows,adj,pnext⟩ :=
    monic_remainder h.piv out h.path.track.fixed.1
  have ok := Choice.of_pair hf hg h.piv ord hw hz le
  have cap := repeat_bound hist h.piv hf hg out hw hz
  obtain ⟨t,paid,dt⟩ := pay_fee hf hg h.piv hw h.field
    h.path.track.card h.path.track.fixed.1 rfl mon eu ez rows adj
  exact ⟨_,t,⟨h.path.step ok cap,pnext,dt,by nlinarith only [h.cost,paid]⟩,ok,cap,
    fun _ hq => gap_repeated hist h.piv hf hg out hw hz hq⟩

end
end MultiplicationBudget.Low
