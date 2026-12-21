module
public import SP03.BoundaryRouteWindow

/-! Coefficient stabilization for Cauchy sequences of rational-exponent Hahn matrices. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix Filter
set_option maxHeartbeats 2200000

variable {m : ℕ} {U A B : Mat m F} {X V Y : ℕ → Mat m F} {p q a : ℚ}

/-- Simultaneous stabilization of all coefficients strictly below every rational threshold. -/
def Tends (X : ℕ → Mat m F) (A : Mat m F) :=
  ∀ r : ℚ, ∀ᶠ n in atTop, low r (X n - A)

theorem low_zero (r : ℚ) : low r (0 : Mat m F) := low_iff.mpr fun _ _ => part_zero _

theorem has_bound (A : Mat m F) : ∃ r, low r A := by
  by_cases e : A=0
  · exact ⟨0,e.symm ▸ low_zero 0⟩
  obtain ⟨r,l,_⟩ := leading e
  exact ⟨r,l⟩

theorem Tends.const (A : Mat m F) : Tends (fun _ => A) A := by
  intro r
  exact Eventually.of_forall fun _ => by rw [sub_self]; exact low_zero _

theorem Tends.tr (x : Tends X A) : Tends (fun n => (X n)ᵀ) Aᵀ := by
  intro r
  filter_upwards [x r] with n k
  rw [← transpose_sub]
  exact k.tr

theorem Tends.sub (x : Tends X A) (y : Tends Y B) : Tends (fun n => X n-Y n) (A-B) := by
  intro r
  filter_upwards [x r,y r] with n i j
  rw [show X n - Y n - (A - B) = (X n-A) - (Y n-B) by abel]
  exact i.sub j

theorem Tends.neg (x : Tends X A) : Tends (fun n => -X n) (-A) := by
  simpa only [zero_sub] using (Tends.const (0 : Mat m F)).sub x

theorem Tends.mul (x : Tends X A) (y : Tends Y B) : Tends (fun n => X n*Y n) (A*B) := by
  obtain ⟨s,h⟩ := has_bound A
  obtain ⟨t,k⟩ := has_bound B
  intro r
  filter_upwards [x (r-t),y t,y (r-s)] with n i j b
  have w : low t (Y n) := by simpa only [sub_add_cancel] using j.add k
  have d : X n * Y n - A * B = (X n-A) * Y n + A * (Y n-B) := by
    rw [Matrix.sub_mul,Matrix.mul_sub]; abel
  rw [d]
  exact ((i.mul w).mono (by linarith)).add ((h.mul b).mono (by linarith))

theorem Tends.equal (x : Tends X A) (y : Tends Y B)
    (e : ∀ n, X n=Y n) : A=B := by
  apply part_ext
  intro r
  obtain ⟨n,i,j⟩ := ((x (r+1)).and (y (r+1))).exists
  have h := low_iff.mp i r (by linarith)
  have k := low_iff.mp j r (by linarith)
  rw [part_sub,e] at h
  rw [part_sub] at k
  exact (sub_eq_zero.mp h).symm.trans (sub_eq_zero.mp k)

theorem closed (v : Tends V U) (x : Tends X A)
    (c : ∀ n, critical (V n) (X n)) : critical U A := by
  have j := Tends.const (std m F)
  have r := ((v.sub x).tr.mul x).mul j
  exact polynomial_system.mpr ⟨((x.tr.mul j).mul x).equal j (fun n => (c n).1),
    r.tr.equal r.neg (fun n => (polynomial_system.mp (c n)).2)⟩

/-- The order bound need only be monotone and cofinal. -/
structure Precision (b : ℕ → ℚ) : Prop where
  inc : Monotone b
  reaches : ∀ r, ∃ n, r < b n

variable {b : ℕ → ℚ}

theorem Precision.tends (h : Precision b) (d : ∀ n, low (b n) (X n-A)) : Tends X A := by
  intro r
  obtain ⟨n,t⟩ := h.reaches r
  filter_upwards [eventually_ge_atTop n] with k s
  exact (d k).mono (t.le.trans (h.inc s))

theorem Precision.agree (h : Precision b) (step : ∀ n, low (b n) (X (n+1)-X n))
    {i j : ℕ} (s : i ≤ j) {r : ℚ} (l : r < b i) :
    part r (X j) = part r (X i) := by
  induction j, s using Nat.le_induction with
  | base => rfl
  | succ j s ih =>
    have w := low_iff.mp (step j) r (l.trans_le (h.inc s))
    rw [part_sub] at w
    exact (sub_eq_zero.mp w).trans ih

/-- The support of the stabilized coefficients is well ordered. A putative
descending sequence already occurs in one fixed approximation. -/
theorem Precision.assemble (h : Precision b) (step : ∀ n, low (b n) (X (n+1)-X n)) :
    ∃ A, Tends X A ∧ ∀ n, low (b n) (A-X n) := by
  choose k g using h.reaches
  let f (r : ℚ) := part r (X (k r))
  have settled (r : ℚ) (n) (l : r < b n) : f r=part r (X n) := by
    rcases le_total n (k r) with s|s
    · exact h.agree step s l
    exact (h.agree step s (g r)).symm
  have wf (i j : Idx m) : (Function.support (fun r => f r i j)).IsPWO := by
    rw [Set.isPWO_iff_isWF,Set.isWF_iff_no_descending_seq]
    intro y down e
    let n := k (y 0)
    apply Set.isWF_iff_no_descending_seq.mp (X n i j).isWF_support y down
    intro m
    have w : f (y m) i j ≠ 0 := e m
    rw [settled _ n ((down.antitone (Nat.zero_le m)).trans_lt (g _))] at w
    exact w
  let A : Mat m F := of fun i j => ⟨fun r => f r i j,wf i j⟩
  have at_r (r) : part r A=f r := rfl
  refine ⟨A,h.tends ?_,?_⟩
  · intro n
    exact low_iff.mpr fun r l => by rw [part_sub,at_r,settled r n l,sub_self]
  intro n
  exact low_iff.mpr fun r l => by rw [part_sub,at_r,settled r n l,sub_self]

theorem affine (p : ℚ) (ha : 0 < a) : Precision (fun n => p + (n:ℚ)*a) := by
  constructor
  · intro i j e
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) ha.le) _
  intro r
  obtain ⟨n,h⟩ := exists_nat_gt ((r-p)/a)
  exact ⟨n,by linarith [(div_lt_iff₀ ha).mp h]⟩

end SP03.Series.Jet
end
