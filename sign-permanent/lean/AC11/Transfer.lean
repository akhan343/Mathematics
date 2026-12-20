module
public import AC11.Extend
/-! A transfer theorem for small attainable values. -/
@[expose] public section
namespace AC11.Seed
open Finset Equiv Path
noncomputable section
variable {m t : ℕ}

theorem turn_edge (z : ℤ) {k : ℕ} (x : State t) (j : Fin (t+1)) (h : j.val ≠ k) :
    edge z (turn k x) j = edge z x j := by
  simp only [edge,turn_node,turn_base]
  rcases lt_or_gt_of_ne h with he|he
  · rw [ite_eq_left he.le,ite_eq_left (show j.val+1 ≤ k by omega)]
    ring
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem turn_here (z : ℤ) (x : State t) (i : Fin (t+1)) :
    edge z x i - edge z (turn i.val x) i = 2*mixed x i := by
  simp [edge,mixed,turn_node,turn_base]
  ring

variable (A : Mat (m+1)) (v : Tail m)
theorem turn_combined (k : ℕ) (x : State t) :
    combined A v (turn k x) = combined A v x := by simp only [combined,turn_total]

def stage (s : Finset (Fin (t+1))) (x : State t) :=
  W x * (-E x.1) * combined A v x * ∏ i, if i ∈ s then mixed x i else edge (extra v) x i

theorem initial (t : ℕ) :
    (∑ x : State t, stage A v ∅ x) = ∑ x : State t, score A v x (-E x.1 + rest x) := by
  symm
  apply averaging _ _ (t+1)
  intro x
  have hl : (∏ i, edge (extra v) (turn (t+1) x) i) = ∏ i, edge (extra v) x i :=
    prod_congr rfl fun i _ => turn_edge _ x i i.isLt.ne
  simp [stage,score,turn_E,turn_rest,hl,turn_combined,turn_W]
  ring

theorem advance (s : Finset (Fin (t+1))) (i : Fin (t+1)) (hi : i ∉ s) :
    (∑ x : State t, stage A v s x) = ∑ x, stage A v (insert i s) x := by
  apply averaging _ _ i.val
  intro x
  let P := ∏ j ∈ univ.erase i, if j ∈ s then mixed x j else edge (extra v) x j
  have h₁ (y : State t) (hy : y = x ∨ y = turn i.val x) :
      stage A v s y = W y * (-E y.1) * combined A v y * (edge (extra v) y i * P) := by
    rw [stage,← mul_prod_erase _ _ (mem_univ i),ite_eq_right hi]
    congr 2
    apply prod_congr rfl
    intro j hj
    rcases hy with rfl | rfl
    · rfl
    have hn : j.val ≠ i.val := mt Fin.ext (mem_erase.mp hj).1
    rw [turn_mixed _ _ hn,turn_edge _ _ _ hn]
  have h₂ : stage A v (insert i s) x = W x * (-E x.1) * combined A v x * (mixed x i * P) := by
    rw [stage,← mul_prod_erase _ _ (mem_univ i),ite_eq_left (mem_insert_self _ _)]
    congr 2
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  rw [h₁ x (.inl rfl),h₁ _ (.inr rfl),h₂,turn_W,turn_E,turn_combined,ite_eq_right (not_le.mpr i.isLt)]
  have hh := turn_here (extra v) x i
  rw [show edge (extra v) (turn i.val x) i = edge (extra v) x i - 2*mixed x i by omega]
  ring

theorem reduce (t : ℕ) :
    (∑ x : State t, W x * (-E x.1) * combined A v x * ∏ i, mixed x i) =
    ∑ x : State t, score A v x (-E x.1 + rest x) := by
  have h (s : Finset (Fin (t+1))) :
      (∑ x : State t, stage A v s x) = ∑ x : State t, score A v x (-E x.1 + rest x) := by
    induction s using Finset.induction_on with
    | empty => exact initial _ _ _
    | @insert i s hi ih => rw [← advance A v s i hi,ih]
  simpa [stage] using h univ

theorem attach_per (t : ℕ) (u : Fin m → ℤ) (τ : Perm (Fin m))
    (hp : ∀ i j, A i (τ j).succ = A i j.succ) (hu : ∀ j, u (τ j) = -u j) :
    per (attach t A u) = 2^size t * per A := by
  apply mul_left_cancel₀ (pow_ne_zero (size t + m) (by decide : (2 : ℤ) ≠ 0))
  rw [← outside t A u τ hp hu, ← end_sum]
  simp only [reduce]

theorem transfer (t : ℕ) (ht : 0 < t) (ha : Sign A) (τ : Perm (Fin m))
    (hp : ∀ i j, A i (τ j).succ = A i j.succ) (hi : Function.Involutive τ)
    (hf : ∀ j, τ j ≠ j) (hz : 0 < per A) :
    2^size t * per A ∈ positiveValues (size t + m) :=
  ⟨mul_pos (by positivity) hz,attach t A (orientation τ),
    attach_sign ht ha (orientation_sign τ),attach_per A t _ τ hp (fun j => anti hi j (hf j))⟩

theorem savings {s n : ℕ} (ha : Sign A) (τ : Perm (Fin m))
    (hp : ∀ i j, A i (τ j).succ = A i j.succ) (hi : Function.Involutive τ)
    (hf : ∀ j, τ j ≠ j) (hs : s ≤ m) (hz : per A = 2^(m-s))
    (hn : 6+m ≤ n) (he : Even (n-m)) : (2 : ℤ)^(n-s) ∈ positiveValues n := by
  obtain ⟨k,hk⟩ := he
  have hh : size (k-2) + m = n := by unfold size; omega
  have h := transfer A (k-2) (by omega) ha τ hp hi hf (by rw [hz]; positivity)
  rwa [hh,hz,← pow_add,show size (k-2) + (m-s) = n-s by omega] at h

end
end AC11.Seed
