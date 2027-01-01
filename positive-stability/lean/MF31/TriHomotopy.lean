module
public import MF31.TriId
@[expose] public section
namespace MF31.Cube.Ternary
noncomputable section
open Function
variable {m : ℕ}

theorem nearby (n : ℕ) (F G : Point m → Point m)
    (h : ∀ c : Cell m, Inside c → Boundary c → (∀ i, width (c i) ≤ 2 * (1/3)^n) →
      ∃ (i : Axis m) (q : Prop), ∀ p, InCell p c → (0 < F p i ↔ q) ∧ (0 < G p i ↔ q))
    {w : Test m} (hw : Alt w) : degree n F w = degree n G w := by
  have step (i : Axis m) (b : Seg → Seg) (hb : Face b) (u : Test m) (hu : Alt u) :
      mesh n (gap F G (m+2)) (tr i b whole) u = 0 := by
    have h₀ := whole_good (m:=m)
    have hw₀ : Boundary (tr i b whole) := by
      refine ⟨i,trivial,?_⟩
      rcases hb with rfl|rfl <;> simp [hi,lo,whole]
    apply small (r:=2) (by norm_num) _ _ _ _ _ (h₀.1.cut (.inl hb) i) hw₀
      (by intro j; unfold width; have h₁ := h₀.1.cut (.inl hb) i j; linarith [h₁.1,h₁.2.2])
    intro c hc hb lim
    obtain ⟨j,q,hq⟩ := h c hc hb lim
    have hj : idx m j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    exact (flat F G j.val (m+1) (by omega) c hc ⟨q,by rwa [hj]⟩ hu).2.2
  have hv : bd (mesh n (gap F G (m+2))) whole w = 0 := by
    rw [bd_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [diff_apply,step _ _ (.inr rfl) _ (hw.inside i),step _ _ (.inl rfl) _ (hw.inside i),sub_self]
  rw [bd_mesh] at hv
  have eq (c : Cell m) :
      mesh n (bd (gap F G (m+2))) c w =
      mesh n (cochain F (m+2) - cochain G (m+2)) c w := by
    clear hv step h
    induction n generalizing c with
    | zero => exact identity _ _ _ _ hw
    | succ n ih =>
      have e (l : List (Axis m)) (a : Cell m) :
          applyCuts l (mesh n (bd (gap F G (m+2)))) a w =
          applyCuts l (mesh n (cochain F (m+2) - cochain G (m+2))) a w := by
        induction l generalizing a with
        | nil => exact ih _
        | cons i l hl =>
          simp only [applyCuts,List.foldr_cons] at hl ⊢
          rw [cut3,cut3]
          split <;> simp only [AddMonoidHom.add_apply,hl]
      exact e _ _
  rw [eq,mesh_sub,Pi.sub_apply,AddMonoidHom.sub_apply,sub_eq_zero] at hv
  exact hv

open Set Filter Topology
theorem invariant (H : ℝ × Point m → Point m) (hc : Continuous H)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, x ≠ 0 → H (t,x) ≠ 0) :
    ∃ n : ℕ, ∀ w : Test m, Alt w →
      degree n (fun x => H (0,x)) w = degree n (fun x => H (1,x)) w := by
  let S := Icc (0:ℝ) 1 ×ˢ box (m:=m)
  have cp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have cp' := cp.inter_right (isClosed_le (continuous_const (y:=(1:ℝ)))
    (show Continuous (fun q : ℝ × Point m => ‖q.2‖) from continuous_snd.norm))
  have big (p : Point m) (h : ∃ i, |p i| = 1) : 1 ≤ ‖p‖ := by
    obtain ⟨i,hi⟩ := h
    exact (show 1 ≤ ‖p i‖ by rw [Real.norm_eq_abs,hi]).trans (norm_le_pi_norm p i)
  have hp : (0,fun _ => (1:ℝ)) ∈ S ∩ {q : ℝ × Point m | 1 ≤ ‖q.2‖} :=
    ⟨⟨left_mem_Icc.mpr zero_le_one,fun _ => by simp,fun _ => le_rfl⟩,big _ ⟨0,by simp⟩⟩
  obtain ⟨q,hq,hmin⟩ := cp'.exists_isMinOn ⟨_,hp⟩ hc.norm.continuousOn
  have pos : 0 < ‖H q‖ := norm_pos_iff.mpr (hn q.1 hq.1.1 q.2
    (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hq.2)))
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (cp.uniformContinuousOn_of_continuous hc.continuousOn) _ pos
  obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one (show 0 < δ/2 by positivity) (show (1:ℝ)/3 < 1 by norm_num)
  refine ⟨n,fun w hw => ?_⟩
  let d := fun t : ℝ => degree n (fun x => H (t,x)) w
  have loc (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
      (hst : dist s t < δ) : d s = d t := by
    refine nearby n _ _ ?_ hw
    intro c hci hb lim
    have hc₀ : (t,ctr c) ∈ S := ⟨ht,ctr_mem hci⟩
    have hbd : 1 ≤ ‖ctr c‖ := by
      obtain ⟨i,_,hi⟩ := Wall.ctr_eq hb
      exact big _ ⟨i,hi⟩
    have hl : ¬ ∀ i, ‖H (t,ctr c) i‖ < ‖H q‖ := by
      rw [← pi_norm_lt_iff pos]
      exact not_lt.mpr (hmin ⟨hc₀,hbd⟩)
    push Not at hl
    obtain ⟨i,hi⟩ := hl
    refine ⟨i,0 < H (t,ctr c) i,fun p hpc => ?_⟩
    have hpx : p ∈ box :=
      ⟨fun j => (hci j).1.trans (hpc j).1,fun j => (hpc j).2.trans (hci j).2.2⟩
    have close : dist p (ctr c) < δ := by
      rw [dist_pi_lt_iff hd]
      intro j
      have hw' := lim j
      unfold width at hw'
      rw [Real.dist_eq,abs_lt]
      have hj := ctr_in hci j
      constructor <;> linarith [(hpc j).1,(hpc j).2]
    have e (u : ℝ) (h₁ : u ∈ Icc (0:ℝ) 1) (h₂ : dist u t < δ) :
        0 < H (u,p) i ↔ 0 < H (t,ctr c) i := by
      have h₃ : dist (u,p) (t,ctr c) < δ := max_lt h₂ close
      have near := (dist_pi_lt_iff pos).mp (hu (u,p) ⟨h₁,hpx⟩ _ hc₀ h₃) i
      rw [Real.dist_eq,abs_lt] at near
      rw [Real.norm_eq_abs,le_abs] at hi
      grind
    exact ⟨e s hs hst,e t ht (by rwa [dist_self])⟩
  let _ : TopologicalSpace K := ⊥
  let _ : DiscreteTopology K := ⟨rfl⟩
  have cont : ContinuousOn d (Icc (0:ℝ) 1) := by
    intro t ht
    apply (continuousWithinAt_const (b:=d t)).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hd)]
        with s hs hst
      exact loc s t hs ht hst
    · rfl
  exact isPreconnected_Icc.constant cont (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

end
end MF31.Cube.Ternary
