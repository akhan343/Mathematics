module
public import FR11.FanExact

/-!
# The rectangular form of the integral obstruction

Only one factor needs a filling in the extra dimension. Consequently a
map on a rectangle with a symmetric square inside it already obeys the
second lower bound. This gives rank constraints on measurement rows.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
variable {X : Type} [AddCommGroup X] {R S : X → X → Prop} {r k d : ℕ}

namespace Labels
variable (L : Labels R k) (A : Caps R r)

include L A in
theorem rectangle (hR : ∀ x y, R x y → R (-x) (-y))
    {a : Chain X} (ha : Span (Clique S) a) (he : bd a = cycle r (A.h r))
    (hsmall : ∀ p q : X × X, S p.1 q.1 → R p.2 q.2 → L.f p ≠ -L.f q)
    (e : ℕ) (hr : r = 2^(e+1)) : 2*r+2 ≤ k := by
  by_contra! h
  let b := cycle r (A.h r)
  have hb : Span (Clique R) b := cycle_span hR r (A.fine r le_rfl)
  let n := r+r+1
  let c := cross n (-1) a b
  have hc : Span (fun s => Compatible s ∧ Bounded n s) (push L.f c) := by
    apply (clique_cross n (-1) ha hb).mapped
    intro s hu
    constructor
    · intro i hi j hj
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
      exact hsmall _ _ (hu _ hx _ hy).1 (hu _ hx _ hy).2
    · intro j hj
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
      have := L.bound x
      unfold n
      omega
  have hz : L.D n c = 0 := by
    have h₁ : L.P n c = 0 := north_vanish n hc
    have h₂ : L.Q n c = 0 := by
      refine north_vanish n ?_
      apply hc.mapped
      intro s hs
      refine ⟨hs.1.neg,?_⟩
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      have := hs.2 x hx
      omega
    rw [L.D_eq,h₁,h₂,mul_zero,zero_add]
  obtain ⟨i,rfl⟩ : ∃ i, r = i+1 := ⟨r-1,by
    have : 0 < 2^(e+1) := by positivity
    omega⟩
  obtain ⟨h₁,h₂⟩ := power_of_two e hr
  have hs := full_step (i+1+(i+1)) (hc.mono fun _ ht => ht.1)
  change L.D n c = _ at hs
  rw [hz,bd_push] at hs
  change 0 = L.P (i+1+(i+1)) (bd (cross n (-1) a b)) at hs
  rw [show n = i+1+(i+1)+1 by rfl,bd_cross,he,show bd b = 0 from A.closed le_rfl,
    neg_neg,map_zero,smul_zero,add_zero] at hs
  unfold b at hs
  rw [L.P_cycle_sq _ _ _ h₁] at hs
  have hne := L.nonzero A i h₁ (by omega) h₂
  unfold p q block at hne
  rw [h₁] at hne
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left (by norm_num)))

end Labels

structure Rectangle (d r k : ℕ) where
  F : Vec d × Vec d → Vec k
  cont : Continuous F
  swap : ∀ x y, F (x,y) = F (y,x)
  neg : ∀ x y, F (-x,y) = -F (x,y)
  regular : ∀ x y, x ≠ 0 → y ≠ 0 → (∀ j : Fin d, r < j.val → y j = 0) → F (x,y) ≠ 0

theorem valid_compact (d r : ℕ) : IsCompact {x : Vec d | Valid r x} := by
  have e : {x : Vec d | Valid r x} =
      shell d r ∩ ⋂ j : Fin d, ⋂ _ : r < j.val, {x : Vec d | x j = 0} := by
    ext x
    simp [Valid,shell,and_assoc]
  rw [e]
  exact (compact_shell _ _).inter_right
    (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) continuous_const)

theorem Valid.ne {x : Vec d} (h : Valid r x) : x ≠ 0 :=
  ne_shell (m := r) ⟨h.1,h.2.1⟩

namespace Rectangle
variable (B : Rectangle d r k)

def unit (p : Vec d × Vec d) := NormedSpace.normalize (B.F p)

theorem unit_neg (x y : Vec d) : B.unit (-x,y) = -B.unit (x,y) := by
  simp [unit, B.neg, NormedSpace.normalize]

theorem shell_unit {p : Vec d × Vec d} (hx : Valid (r+1) p.1) (hy : Valid r p.2) :
    ‖B.unit p‖ = 1 :=
  NormedSpace.norm_normalize (B.regular _ _ hx.ne hy.ne hy.2.2)

theorem mesh : ∃ ε : ℝ, 0 < ε ∧ ∀ p q : Vec d × Vec d,
    Near (r+1) ε p.1 q.1 → Near r (ε/2) p.2 q.2 → dist (B.unit p) (B.unit q) < 1 := by
  let T := {x : Vec d | Valid (r+1) x} ×ˢ {x : Vec d | Valid r x}
  have hc : ContinuousOn B.unit T := by
    change ContinuousOn ((fun p => ‖B.F p‖⁻¹) • B.F) _
    apply ContinuousOn.smul _ B.cont.continuousOn
    apply B.cont.norm.continuousOn.inv₀
    intro p hp
    have hx : Valid (r+1) p.1 := hp.1
    have hy : Valid r p.2 := hp.2
    exact norm_ne_zero_iff.mpr (B.regular _ _ hx.ne hy.ne hy.2.2)
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuousOn_iff.mp
    (((valid_compact d (r+1)).prod (valid_compact d r)).uniformContinuousOn_of_continuous hc)
    1 one_pos
  refine ⟨ε,hε,fun p q h₁ h₂ => he p ⟨h₁.1,h₂.1⟩ q ⟨h₁.2.1,h₂.2.1⟩ ?_⟩
  rw [dist_eq_norm,Prod.norm_def]
  exact max_lt h₁.2.2 (by exact h₂.2.2.trans (by linarith))

include B in
theorem lower (e : ℕ) (hr : r = 2^(e+1)) (hd : r+1 < d) : 2*r+2 ≤ k := by
  let : NeZero k := by
    constructor
    intro hz
    subst k
    let j : Fin d := ⟨r,by omega⟩
    have hv := valid_axis j
    exact B.regular _ _ hv.ne hv.ne hv.2.2 (Subsingleton.elim _ _)
  obtain ⟨ε,hε,h⟩ := B.mesh
  obtain ⟨A⟩ := caps (d := d) (m := r) (by omega) (show 0 < ε/2 by positivity)
  have hs (p q : Vec d × Vec d) (h₁ : Near (r+1) ε p.1 q.1) (h₂ : Near r (ε/2) p.2 q.2) :
      label (B.unit p) ≠ -label (B.unit q) :=
    label_ne (B.shell_unit (p := p) h₁.1 h₂.1)
      (B.shell_unit (p := q) h₁.2.1 h₂.2.1) (h _ _ h₁ h₂)
  let L : Labels (Near (d := d) r (ε/2)) k :=
    { f := fun p => label (B.unit p)
      swap := fun x y => by rw [unit,B.swap]; rfl
      neg := fun x y => by rw [B.unit_neg,label_neg]
      small := fun p q h₁ h₂ => hs p q
        ⟨h₁.1.mono (by omega),h₁.2.1.mono (by omega),by linarith [h₁.2.2]⟩ h₂
      bound := fun _ => label_bound _ }
  obtain ⟨a,ha,he⟩ := fill_near hd hε
    (cycle_span (near_neg _ _) r (A.fine r le_rfl)) (A.closed le_rfl)
  exact L.rectangle A (near_neg _ _) ha he hs e hr

end Rectangle
end FR11.Fan
