module
public import FR11.FanBounds

/-!
# From continuous maps to signed labels

Break ties in the choice of a largest absolute coordinate by a rule that
depends only on the absolute values. The resulting labelling is exactly
odd, including away from the compact shell used for the estimates.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan

variable {d k : ℕ}

section Labelling
variable [NeZero k]

def indexOfMax (w : Vec k) : Fin k :=
  (Finset.exists_max_image Finset.univ w Finset.univ_nonempty).choose

def idx (v : Vec k) := indexOfMax (fun i => |v i|)

theorem idx_eq (v : Vec k) : |v (idx v)| = ‖v‖ := by
  rw [← Real.norm_eq_abs]
  refine le_antisymm (norm_le_pi_norm _ _) ?_
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (Finset.exists_max_image Finset.univ (fun j => |v j|) Finset.univ_nonempty).choose_spec.2
    i (Finset.mem_univ _)

theorem idx_neg (v : Vec k) : idx (-v) = idx v := by simp [idx]

def label (v : Vec k) : ℤ :=
  if v (idx v) > 0 then (idx v).val + 1 else
    if v (idx v) < 0 then -((idx v).val + 1 : ℤ) else 0

theorem label_neg (v : Vec k) : label (-v) = -label v := by
  unfold label
  rw [idx_neg,Pi.neg_apply]
  rcases lt_trichotomy (v (idx v)) 0 with h|h|h
  · simp [h,h.not_gt]
  · simp [h]
  · simp [h,h.not_gt]

theorem label_bound (v : Vec k) : -(k:ℤ) ≤ label v ∧ label v ≤ k := by
  have h := (idx v).isLt
  unfold label
  split_ifs <;> omega

theorem label_cases {v : Vec k} (h : ‖v‖ = 1) :
    (v (idx v) = 1 ∧ label v = (idx v).val + 1) ∨
    (v (idx v) = -1 ∧ label v = -((idx v).val + 1 : ℤ)) := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ((idx_eq v).trans h) with he|he
  · exact Or.inl ⟨he,by norm_num [label,he]⟩
  · exact Or.inr ⟨he,by norm_num [label,he]⟩

theorem label_ne {v w : Vec k} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : dist v w < 1) :
    label v ≠ -label w := by
  intro he
  have h : |v (idx v) - w (idx v)| < 1 := by
    rw [dist_eq_norm] at hd
    simpa using (norm_le_pi_norm (v-w) (idx v)).trans_lt hd
  rcases label_cases hv with ⟨hx,hx'⟩ | ⟨hx,hx'⟩ <;>
    rcases label_cases hw with ⟨hy,hy'⟩ | ⟨hy,hy'⟩
  all_goals
    have e : idx v = idx w := Fin.ext (by omega)
    rw [hx,e,hy] at h
    norm_num at h
  all_goals omega

end Labelling

def shell (d m : ℕ) : Set (Vec d) := {x | (1/3 : ℝ)^m ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

theorem compact_shell (d m : ℕ) : IsCompact (shell d m) := by
  apply (isCompact_closedBall (0 : Vec d) 1).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx.2

theorem ne_shell {m : ℕ} {x : Vec d} (h : x ∈ shell d m) : x ≠ 0 :=
  norm_pos_iff.mp ((show (0:ℝ) < (1/3)^m by positivity).trans_le h.1)

structure SymmetricMap (d k : ℕ) where
  F : Vec d × Vec d → Vec k
  cont : Continuous F
  swap : ∀ x y, F (x,y) = F (y,x)
  neg : ∀ x y, F (-x,y) = -F (x,y)
  regular : ∀ x y, x ≠ 0 → y ≠ 0 → F (x,y) ≠ 0

namespace SymmetricMap
variable (B : SymmetricMap d k)

def unit (p : Vec d × Vec d) := NormedSpace.normalize (B.F p)

theorem unit_neg (x y : Vec d) : B.unit (-x,y) = -B.unit (x,y) := by
  simp [unit, B.neg, NormedSpace.normalize]

theorem shell_unit {m : ℕ} {p : Vec d × Vec d} (h : p ∈ shell d m ×ˢ shell d m) :
    ‖B.unit p‖ = 1 :=
  NormedSpace.norm_normalize (B.regular _ _ (ne_shell h.1) (ne_shell h.2))

theorem mesh (m : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ p q : Vec d × Vec d,
    Near m ε p.1 q.1 → Near m ε p.2 q.2 → dist (B.unit p) (B.unit q) < 1 := by
  have hc : ContinuousOn B.unit (shell d m ×ˢ shell d m) := by
    change ContinuousOn ((fun p => ‖B.F p‖⁻¹) • B.F) _
    apply ContinuousOn.smul _ B.cont.continuousOn
    exact B.cont.norm.continuousOn.inv₀ (fun p h =>
      norm_ne_zero_iff.mpr (B.regular _ _ (ne_shell h.1) (ne_shell h.2)))
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuousOn_iff.mp
    (((compact_shell d m).prod (compact_shell d m)).uniformContinuousOn_of_continuous hc)
    1 one_pos
  refine ⟨ε,hε,fun p q h₁ h₂ => he p ⟨⟨h₁.1.1,h₁.1.2.1⟩,⟨h₂.1.1,h₂.1.2.1⟩⟩
    q ⟨⟨h₁.2.1.1,h₁.2.1.2.1⟩,⟨h₂.2.1.1,h₂.2.1.2.1⟩⟩ ?_⟩
  rw [dist_eq_norm,Prod.norm_def]
  exact max_lt h₁.2.2 h₂.2.2

include B in
theorem discretize {m : ℕ} (hm : m < d) :
    ∃ ε : ℝ, 0 < ε ∧ Nonempty (Labels (Near (d := d) m ε) k) := by
  let : NeZero k := by
    constructor
    intro he
    subst k
    let x : Vec d := Pi.single ⟨m,hm⟩ 1
    have hx : x ≠ 0 := norm_ne_zero_iff.mp (by simp [x,Pi.norm_single])
    exact B.regular x x hx hx (Subsingleton.elim _ _)
  obtain ⟨ε,hε,h⟩ := B.mesh m
  refine ⟨ε,hε,⟨fun p => label (B.unit p),?_,?_,?_,fun p => label_bound _⟩⟩
  · intro x y
    rw [unit,B.swap]
    rfl
  · intro x y
    rw [B.unit_neg,label_neg]
  · intro p q h₁ h₂
    exact label_ne (B.shell_unit (m := m) (p := p) ⟨⟨h₁.1.1,h₁.1.2.1⟩,
      ⟨h₂.1.1,h₂.1.2.1⟩⟩) (B.shell_unit (m := m) (p := q)
      ⟨⟨h₁.2.1.1,h₁.2.1.2.1⟩,⟨h₂.2.1.1,h₂.2.1.2.1⟩⟩) (h _ _ h₁ h₂)

include B in
theorem lower {i : ℕ} (hd : i+1 < d) (hi : parity (i+1) = 1)
    (ho : (((i+(i+1)).choose i : ℕ) : ZMod 2) = 1) : 2*(i+1)+1 ≤ k := by
  obtain ⟨ε,hε,⟨L⟩⟩ := B.discretize hd
  obtain ⟨A⟩ := caps hd hε
  exact L.lower A i hi (by omega) ho

include B in
theorem lower_extra {i : ℕ} (hd : i+2 < d) (hi : parity (i+1) = 1)
    (ho : (((i+(i+1)).choose i : ℕ) : ZMod 2) = 1) : 2*(i+1)+2 ≤ k := by
  obtain ⟨ε,hε,⟨L⟩⟩ := B.discretize hd
  obtain ⟨A⟩ := caps hd hε
  exact L.lower_extra A (near_neg _ _) i hi (by omega) ho

end SymmetricMap
end FR11.Fan
