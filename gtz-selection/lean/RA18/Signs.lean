module
public import RA18.Dual
@[expose] public section
/-! A signed triangle covering inequality for six vertices.
Switching at the first vertex leaves ten free signs. A kernel-reduced
Boolean implication finds one of thirty possible disjoint packings. -/
open Finset
noncomputable section
namespace RA18.Signs

def both (a b c d : Bool) : Bool :=
  (a || b || c || d) && !(a && b && c && d)

def odd3 (a b c : Bool) : Bool := xor (xor a b) c

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 16000 in
private theorem packings : ∀
    (b012 b013 b014 b015 b023 b024 b025 b034 b035 b045 : Bool),
    let b123 := (odd3 b012 b013 b023)
    let b124 := (odd3 b012 b014 b024)
    let b125 := (odd3 b012 b015 b025)
    let b134 := (odd3 b013 b014 b034)
    let b135 := (odd3 b013 b015 b035)
    let b145 := (odd3 b014 b015 b045)
    let b234 := (odd3 b023 b024 b034)
    let b235 := (odd3 b023 b025 b035)
    let b245 := (odd3 b024 b025 b045)
    let b345 := (odd3 b034 b035 b045)
    both b012 b013 b014 b015 = true →
    both b012 b023 b024 b025 = true →
    both b013 b023 b034 b035 = true →
    both b014 b024 b034 b045 = true →
    both b015 b025 b035 b045 = true →
    both b012 b123 b124 b125 = true →
    both b013 b123 b134 b135 = true →
    both b014 b124 b134 b145 = true →
    both b015 b125 b135 b145 = true →
    both b023 b123 b234 b235 = true →
    both b024 b124 b234 b245 = true →
    both b025 b125 b235 b245 = true →
    both b034 b134 b234 b345 = true →
    both b035 b135 b235 b345 = true →
    both b045 b145 b245 b345 = true →
    (b012 = true ∧ b034 = true ∧ b135 = true ∧ b245 = true) ∨
    (b012 = true ∧ b034 = true ∧ b145 = true ∧ b235 = true) ∨
    (b012 = true ∧ b035 = true ∧ b134 = true ∧ b245 = true) ∨
    (b012 = true ∧ b035 = true ∧ b145 = true ∧ b234 = true) ∨
    (b012 = true ∧ b045 = true ∧ b134 = true ∧ b235 = true) ∨
    (b012 = true ∧ b045 = true ∧ b135 = true ∧ b234 = true) ∨
    (b013 = true ∧ b024 = true ∧ b125 = true ∧ b345 = true) ∨
    (b013 = true ∧ b024 = true ∧ b145 = true ∧ b235 = true) ∨
    (b013 = true ∧ b025 = true ∧ b124 = true ∧ b345 = true) ∨
    (b013 = true ∧ b025 = true ∧ b145 = true ∧ b234 = true) ∨
    (b013 = true ∧ b045 = true ∧ b124 = true ∧ b235 = true) ∨
    (b013 = true ∧ b045 = true ∧ b125 = true ∧ b234 = true) ∨
    (b014 = true ∧ b023 = true ∧ b125 = true ∧ b345 = true) ∨
    (b014 = true ∧ b023 = true ∧ b135 = true ∧ b245 = true) ∨
    (b014 = true ∧ b025 = true ∧ b123 = true ∧ b345 = true) ∨
    (b014 = true ∧ b025 = true ∧ b135 = true ∧ b234 = true) ∨
    (b014 = true ∧ b035 = true ∧ b123 = true ∧ b245 = true) ∨
    (b014 = true ∧ b035 = true ∧ b125 = true ∧ b234 = true) ∨
    (b015 = true ∧ b023 = true ∧ b124 = true ∧ b345 = true) ∨
    (b015 = true ∧ b023 = true ∧ b134 = true ∧ b245 = true) ∨
    (b015 = true ∧ b024 = true ∧ b123 = true ∧ b345 = true) ∨
    (b015 = true ∧ b024 = true ∧ b134 = true ∧ b235 = true) ∨
    (b015 = true ∧ b034 = true ∧ b123 = true ∧ b245 = true) ∨
    (b015 = true ∧ b034 = true ∧ b124 = true ∧ b235 = true) ∨
    (b023 = true ∧ b045 = true ∧ b124 = true ∧ b135 = true) ∨
    (b023 = true ∧ b045 = true ∧ b125 = true ∧ b134 = true) ∨
    (b024 = true ∧ b035 = true ∧ b123 = true ∧ b145 = true) ∨
    (b024 = true ∧ b035 = true ∧ b125 = true ∧ b134 = true) ∨
    (b025 = true ∧ b034 = true ∧ b123 = true ∧ b145 = true) ∨
    (b025 = true ∧ b034 = true ∧ b124 = true ∧ b135 = true) := by
  decide +kernel


abbrev Vertex := Fin 6
abbrev Array6 := Vertex → Vertex → ℝ

def tri (x : Array6) (i j k : Vertex) : Bool :=
  decide (0 < x i j * x j k * x k i)

variable {x : Array6} (hx : ∀ i j, x i j = x j i)
    (hp : ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ 0 < x i j * x j k * x k i)
    (hm : ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ x i j * x j k * x k i < 0)

private theorem rotate (i j k : Vertex) : tri x i j k = tri x k i j := by
  unfold tri
  rw [show x i j * x j k * x k i = x k i * x i j * x j k by ring]

include hx in
private theorem flip (i j k : Vertex) : tri x i j k = tri x i k j := by
  unfold tri
  rw [hx i j,hx j k,hx k i,show x j i * x k j * x i k = x i k * x k j * x j i by ring]

include hp in
private theorem edge_nonzero (i j : Vertex) (h : i ≠ j) : x i j ≠ 0 := by
  obtain ⟨_,_,_,hpos⟩ := hp i j h
  intro hz
  simp [hz] at hpos

private theorem three_signs (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    odd3 (decide (0 < a)) (decide (0 < b)) (decide (0 < c)) = decide (0 < a*b*c) := by
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb <;>
    rcases lt_or_gt_of_ne hc with hc|hc <;>
    simp [odd3,mul_pos_iff,mul_neg_iff,ha,hb,hc,not_lt_of_ge ha.le,not_lt_of_ge hb.le,not_lt_of_ge hc.le]

include hx hp in
private theorem parity (i j k : Vertex) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    odd3 (tri x 0 i j) (tri x 0 i k) (tri x 0 j k) = tri x i j k := by
  have h0i := edge_nonzero hp _ _ hi.symm
  have h0j := edge_nonzero hp _ _ hj.symm
  have h0k := edge_nonzero hp _ _ hk.symm
  have hij' := edge_nonzero hp _ _ hij
  have hik' := edge_nonzero hp _ _ hik
  have hjk' := edge_nonzero hp _ _ hjk
  unfold tri
  rw [hx j 0,hx k 0,hx k i,three_signs _ _ _
    (by exact mul_ne_zero (mul_ne_zero h0i hij') h0j)
    (by exact mul_ne_zero (mul_ne_zero h0i hik') h0k)
    (by exact mul_ne_zero (mul_ne_zero h0j hjk') h0k)]
  have hs := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero h0i h0j) h0k)
  rw [show (x 0 i*x i j*x 0 j)*(x 0 i*x i k*x 0 k)*(x 0 j*x j k*x 0 k) =
      (x 0 i*x 0 j*x 0 k)^2 * (x i j*x j k*x i k) by ring]
  exact decide_eq_decide.mpr (mul_pos_iff_of_pos_left hs)

include hp hm in
private theorem mixed (i j a b c d : Vertex) (hij : i ≠ j)
    (hall : ∀ k, k ≠ i → k ≠ j → k = a ∨ k = b ∨ k = c ∨ k = d) :
    both (tri x i j a) (tri x i j b) (tri x i j c) (tri x i j d) = true := by
  obtain ⟨k,hki,hkj,hkp⟩ := hp i j hij
  obtain ⟨l,hli,hlj,hlm⟩ := hm i j hij
  have ha : (tri x i j a || tri x i j b || tri x i j c || tri x i j d) = true := by
    rcases hall _ hki hkj with rfl|rfl|rfl|rfl <;> simp [tri,hkp]
  have hb : (tri x i j a && tri x i j b && tri x i j c && tri x i j d) = false := by
    rcases hall _ hli hlj with rfl|rfl|rfl|rfl <;> simp [tri,not_lt_of_ge hlm.le]
  simp [both,ha,hb]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8000 in
include hx hp hm in
private theorem actual_pack :
    (tri x 0 1 2 = true ∧ tri x 0 3 4 = true ∧ tri x 1 3 5 = true ∧ tri x 2 4 5 = true) ∨
    (tri x 0 1 2 = true ∧ tri x 0 3 4 = true ∧ tri x 1 4 5 = true ∧ tri x 2 3 5 = true) ∨
    (tri x 0 1 2 = true ∧ tri x 0 3 5 = true ∧ tri x 1 3 4 = true ∧ tri x 2 4 5 = true) ∨
    (tri x 0 1 2 = true ∧ tri x 0 3 5 = true ∧ tri x 1 4 5 = true ∧ tri x 2 3 4 = true) ∨
    (tri x 0 1 2 = true ∧ tri x 0 4 5 = true ∧ tri x 1 3 4 = true ∧ tri x 2 3 5 = true) ∨
    (tri x 0 1 2 = true ∧ tri x 0 4 5 = true ∧ tri x 1 3 5 = true ∧ tri x 2 3 4 = true) ∨
    (tri x 0 1 3 = true ∧ tri x 0 2 4 = true ∧ tri x 1 2 5 = true ∧ tri x 3 4 5 = true) ∨
    (tri x 0 1 3 = true ∧ tri x 0 2 4 = true ∧ tri x 1 4 5 = true ∧ tri x 2 3 5 = true) ∨
    (tri x 0 1 3 = true ∧ tri x 0 2 5 = true ∧ tri x 1 2 4 = true ∧ tri x 3 4 5 = true) ∨
    (tri x 0 1 3 = true ∧ tri x 0 2 5 = true ∧ tri x 1 4 5 = true ∧ tri x 2 3 4 = true) ∨
    (tri x 0 1 3 = true ∧ tri x 0 4 5 = true ∧ tri x 1 2 4 = true ∧ tri x 2 3 5 = true) ∨
    (tri x 0 1 3 = true ∧ tri x 0 4 5 = true ∧ tri x 1 2 5 = true ∧ tri x 2 3 4 = true) ∨
    (tri x 0 1 4 = true ∧ tri x 0 2 3 = true ∧ tri x 1 2 5 = true ∧ tri x 3 4 5 = true) ∨
    (tri x 0 1 4 = true ∧ tri x 0 2 3 = true ∧ tri x 1 3 5 = true ∧ tri x 2 4 5 = true) ∨
    (tri x 0 1 4 = true ∧ tri x 0 2 5 = true ∧ tri x 1 2 3 = true ∧ tri x 3 4 5 = true) ∨
    (tri x 0 1 4 = true ∧ tri x 0 2 5 = true ∧ tri x 1 3 5 = true ∧ tri x 2 3 4 = true) ∨
    (tri x 0 1 4 = true ∧ tri x 0 3 5 = true ∧ tri x 1 2 3 = true ∧ tri x 2 4 5 = true) ∨
    (tri x 0 1 4 = true ∧ tri x 0 3 5 = true ∧ tri x 1 2 5 = true ∧ tri x 2 3 4 = true) ∨
    (tri x 0 1 5 = true ∧ tri x 0 2 3 = true ∧ tri x 1 2 4 = true ∧ tri x 3 4 5 = true) ∨
    (tri x 0 1 5 = true ∧ tri x 0 2 3 = true ∧ tri x 1 3 4 = true ∧ tri x 2 4 5 = true) ∨
    (tri x 0 1 5 = true ∧ tri x 0 2 4 = true ∧ tri x 1 2 3 = true ∧ tri x 3 4 5 = true) ∨
    (tri x 0 1 5 = true ∧ tri x 0 2 4 = true ∧ tri x 1 3 4 = true ∧ tri x 2 3 5 = true) ∨
    (tri x 0 1 5 = true ∧ tri x 0 3 4 = true ∧ tri x 1 2 3 = true ∧ tri x 2 4 5 = true) ∨
    (tri x 0 1 5 = true ∧ tri x 0 3 4 = true ∧ tri x 1 2 4 = true ∧ tri x 2 3 5 = true) ∨
    (tri x 0 2 3 = true ∧ tri x 0 4 5 = true ∧ tri x 1 2 4 = true ∧ tri x 1 3 5 = true) ∨
    (tri x 0 2 3 = true ∧ tri x 0 4 5 = true ∧ tri x 1 2 5 = true ∧ tri x 1 3 4 = true) ∨
    (tri x 0 2 4 = true ∧ tri x 0 3 5 = true ∧ tri x 1 2 3 = true ∧ tri x 1 4 5 = true) ∨
    (tri x 0 2 4 = true ∧ tri x 0 3 5 = true ∧ tri x 1 2 5 = true ∧ tri x 1 3 4 = true) ∨
    (tri x 0 2 5 = true ∧ tri x 0 3 4 = true ∧ tri x 1 2 3 = true ∧ tri x 1 4 5 = true) ∨
    (tri x 0 2 5 = true ∧ tri x 0 3 4 = true ∧ tri x 1 2 4 = true ∧ tri x 1 3 5 = true) := by
  have cert := packings
    (tri x 0 1 2) (tri x 0 1 3) (tri x 0 1 4) (tri x 0 1 5) (tri x 0 2 3)
    (tri x 0 2 4) (tri x 0 2 5) (tri x 0 3 4) (tri x 0 3 5) (tri x 0 4 5)
  dsimp only at cert
  have hpar (i j k : Vertex) (h : i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
    parity hx hp i j k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  rw [hpar 1 2 3 (by decide),
      hpar 1 2 4 (by decide),
      hpar 1 2 5 (by decide),
      hpar 1 3 4 (by decide),
      hpar 1 3 5 (by decide),
      hpar 1 4 5 (by decide),
      hpar 2 3 4 (by decide),
      hpar 2 3 5 (by decide),
      hpar 2 4 5 (by decide),
      hpar 3 4 5 (by decide)] at cert
  apply cert
  · have h := mixed hp hm 0 1 2 3 4 5 (by decide) (by decide)
    exact h
  · have h := mixed hp hm 0 2 1 3 4 5 (by decide) (by decide)
    rw [flip hx 0 2 1] at h
    exact h
  · have h := mixed hp hm 0 3 1 2 4 5 (by decide) (by decide)
    rw [flip hx 0 3 1, flip hx 0 3 2] at h
    exact h
  · have h := mixed hp hm 0 4 1 2 3 5 (by decide) (by decide)
    rw [flip hx 0 4 1, flip hx 0 4 2, flip hx 0 4 3] at h
    exact h
  · have h := mixed hp hm 0 5 1 2 3 4 (by decide) (by decide)
    rw [flip hx 0 5 1, flip hx 0 5 2, flip hx 0 5 3, flip hx 0 5 4] at h
    exact h
  · have h := mixed hp hm 1 2 0 3 4 5 (by decide) (by decide)
    rw [rotate (x := x) 1 2 0] at h
    exact h
  · have h := mixed hp hm 1 3 0 2 4 5 (by decide) (by decide)
    rw [rotate (x := x) 1 3 0, flip hx 1 3 2] at h
    exact h
  · have h := mixed hp hm 1 4 0 2 3 5 (by decide) (by decide)
    rw [rotate (x := x) 1 4 0, flip hx 1 4 2, flip hx 1 4 3] at h
    exact h
  · have h := mixed hp hm 1 5 0 2 3 4 (by decide) (by decide)
    rw [rotate (x := x) 1 5 0, flip hx 1 5 2, flip hx 1 5 3, flip hx 1 5 4] at h
    exact h
  · have h := mixed hp hm 2 3 0 1 4 5 (by decide) (by decide)
    rw [rotate (x := x) 2 3 0, rotate (x := x) 2 3 1] at h
    exact h
  · have h := mixed hp hm 2 4 0 1 3 5 (by decide) (by decide)
    rw [rotate (x := x) 2 4 0, rotate (x := x) 2 4 1, flip hx 2 4 3] at h
    exact h
  · have h := mixed hp hm 2 5 0 1 3 4 (by decide) (by decide)
    rw [rotate (x := x) 2 5 0, rotate (x := x) 2 5 1, flip hx 2 5 3, flip hx 2 5 4] at h
    exact h
  · have h := mixed hp hm 3 4 0 1 2 5 (by decide) (by decide)
    rw [rotate (x := x) 3 4 0, rotate (x := x) 3 4 1, rotate (x := x) 3 4 2] at h
    exact h
  · have h := mixed hp hm 3 5 0 1 2 4 (by decide) (by decide)
    rw [rotate (x := x) 3 5 0, rotate (x := x) 3 5 1, rotate (x := x) 3 5 2, flip hx 3 5 4] at h
    exact h
  · have h := mixed hp hm 4 5 0 1 2 3 (by decide) (by decide)
    rw [rotate (x := x) 4 5 0, rotate (x := x) 4 5 1, rotate (x := x) 4 5 2, rotate (x := x) 4 5 3] at h
    exact h

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
/-- A positive triangle covering inequality. The diagonal entries are unused. -/
theorem four (x d : Fin 6 → Fin 6 → ℝ)
    (hx : ∀ i j, x i j = x j i) (hd : ∀ i j, d i j = d j i)
    (hn : ∀ i j, i ≠ j → 0 ≤ d i j)
    (hp : ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ 0 < x i j * x j k * x k i)
    (hm : ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ x i j * x j k * x k i < 0)
    (hw : ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
      0 < x i j * x j k * x k i → 1 ≤ d i j + d j k + d k i) :
    4 ≤ ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), d i j := by
  have wt (i j k : Fin 6) (h : i ≠ j ∧ j ≠ k ∧ k ≠ i) (ht : tri x i j k = true) :
      1 ≤ d i j + d i k + d j k := by
    have he := hw i j k h.1 h.2.1 h.2.2 (of_decide_eq_true ht)
    rw [hd k i] at he
    linarith only [he]
  have total : (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), d i j) =
    d 0 1 + d 0 2 + d 0 3 + d 0 4 + d 0 5 +
    d 1 2 + d 1 3 + d 1 4 + d 1 5 + d 2 3 +
    d 2 4 + d 2 5 + d 3 4 + d 3 5 + d 4 5 := by
    norm_num [sum_filter,Fin.sum_univ_succ]
    ring
  rw [total]
  rcases actual_pack hx hp hm with
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩ |
    ⟨h₁,h₂,h₃,h₄⟩
  · linarith only [wt 0 1 2 (by decide) h₁, wt 0 3 4 (by decide) h₂,
      wt 1 3 5 (by decide) h₃, wt 2 4 5 (by decide) h₄,
      hn 0 5 (by decide), hn 1 4 (by decide), hn 2 3 (by decide)]
  · linarith only [wt 0 1 2 (by decide) h₁, wt 0 3 4 (by decide) h₂,
      wt 1 4 5 (by decide) h₃, wt 2 3 5 (by decide) h₄,
      hn 0 5 (by decide), hn 1 3 (by decide), hn 2 4 (by decide)]
  · linarith only [wt 0 1 2 (by decide) h₁, wt 0 3 5 (by decide) h₂,
      wt 1 3 4 (by decide) h₃, wt 2 4 5 (by decide) h₄,
      hn 0 4 (by decide), hn 1 5 (by decide), hn 2 3 (by decide)]
  · linarith only [wt 0 1 2 (by decide) h₁, wt 0 3 5 (by decide) h₂,
      wt 1 4 5 (by decide) h₃, wt 2 3 4 (by decide) h₄,
      hn 0 4 (by decide), hn 1 3 (by decide), hn 2 5 (by decide)]
  · linarith only [wt 0 1 2 (by decide) h₁, wt 0 4 5 (by decide) h₂,
      wt 1 3 4 (by decide) h₃, wt 2 3 5 (by decide) h₄,
      hn 0 3 (by decide), hn 1 5 (by decide), hn 2 4 (by decide)]
  · linarith only [wt 0 1 2 (by decide) h₁, wt 0 4 5 (by decide) h₂,
      wt 1 3 5 (by decide) h₃, wt 2 3 4 (by decide) h₄,
      hn 0 3 (by decide), hn 1 4 (by decide), hn 2 5 (by decide)]
  · linarith only [wt 0 1 3 (by decide) h₁, wt 0 2 4 (by decide) h₂,
      wt 1 2 5 (by decide) h₃, wt 3 4 5 (by decide) h₄,
      hn 0 5 (by decide), hn 1 4 (by decide), hn 2 3 (by decide)]
  · linarith only [wt 0 1 3 (by decide) h₁, wt 0 2 4 (by decide) h₂,
      wt 1 4 5 (by decide) h₃, wt 2 3 5 (by decide) h₄,
      hn 0 5 (by decide), hn 1 2 (by decide), hn 3 4 (by decide)]
  · linarith only [wt 0 1 3 (by decide) h₁, wt 0 2 5 (by decide) h₂,
      wt 1 2 4 (by decide) h₃, wt 3 4 5 (by decide) h₄,
      hn 0 4 (by decide), hn 1 5 (by decide), hn 2 3 (by decide)]
  · linarith only [wt 0 1 3 (by decide) h₁, wt 0 2 5 (by decide) h₂,
      wt 1 4 5 (by decide) h₃, wt 2 3 4 (by decide) h₄,
      hn 0 4 (by decide), hn 1 2 (by decide), hn 3 5 (by decide)]
  · linarith only [wt 0 1 3 (by decide) h₁, wt 0 4 5 (by decide) h₂,
      wt 1 2 4 (by decide) h₃, wt 2 3 5 (by decide) h₄,
      hn 0 2 (by decide), hn 1 5 (by decide), hn 3 4 (by decide)]
  · linarith only [wt 0 1 3 (by decide) h₁, wt 0 4 5 (by decide) h₂,
      wt 1 2 5 (by decide) h₃, wt 2 3 4 (by decide) h₄,
      hn 0 2 (by decide), hn 1 4 (by decide), hn 3 5 (by decide)]
  · linarith only [wt 0 1 4 (by decide) h₁, wt 0 2 3 (by decide) h₂,
      wt 1 2 5 (by decide) h₃, wt 3 4 5 (by decide) h₄,
      hn 0 5 (by decide), hn 1 3 (by decide), hn 2 4 (by decide)]
  · linarith only [wt 0 1 4 (by decide) h₁, wt 0 2 3 (by decide) h₂,
      wt 1 3 5 (by decide) h₃, wt 2 4 5 (by decide) h₄,
      hn 0 5 (by decide), hn 1 2 (by decide), hn 3 4 (by decide)]
  · linarith only [wt 0 1 4 (by decide) h₁, wt 0 2 5 (by decide) h₂,
      wt 1 2 3 (by decide) h₃, wt 3 4 5 (by decide) h₄,
      hn 0 3 (by decide), hn 1 5 (by decide), hn 2 4 (by decide)]
  · linarith only [wt 0 1 4 (by decide) h₁, wt 0 2 5 (by decide) h₂,
      wt 1 3 5 (by decide) h₃, wt 2 3 4 (by decide) h₄,
      hn 0 3 (by decide), hn 1 2 (by decide), hn 4 5 (by decide)]
  · linarith only [wt 0 1 4 (by decide) h₁, wt 0 3 5 (by decide) h₂,
      wt 1 2 3 (by decide) h₃, wt 2 4 5 (by decide) h₄,
      hn 0 2 (by decide), hn 1 5 (by decide), hn 3 4 (by decide)]
  · linarith only [wt 0 1 4 (by decide) h₁, wt 0 3 5 (by decide) h₂,
      wt 1 2 5 (by decide) h₃, wt 2 3 4 (by decide) h₄,
      hn 0 2 (by decide), hn 1 3 (by decide), hn 4 5 (by decide)]
  · linarith only [wt 0 1 5 (by decide) h₁, wt 0 2 3 (by decide) h₂,
      wt 1 2 4 (by decide) h₃, wt 3 4 5 (by decide) h₄,
      hn 0 4 (by decide), hn 1 3 (by decide), hn 2 5 (by decide)]
  · linarith only [wt 0 1 5 (by decide) h₁, wt 0 2 3 (by decide) h₂,
      wt 1 3 4 (by decide) h₃, wt 2 4 5 (by decide) h₄,
      hn 0 4 (by decide), hn 1 2 (by decide), hn 3 5 (by decide)]
  · linarith only [wt 0 1 5 (by decide) h₁, wt 0 2 4 (by decide) h₂,
      wt 1 2 3 (by decide) h₃, wt 3 4 5 (by decide) h₄,
      hn 0 3 (by decide), hn 1 4 (by decide), hn 2 5 (by decide)]
  · linarith only [wt 0 1 5 (by decide) h₁, wt 0 2 4 (by decide) h₂,
      wt 1 3 4 (by decide) h₃, wt 2 3 5 (by decide) h₄,
      hn 0 3 (by decide), hn 1 2 (by decide), hn 4 5 (by decide)]
  · linarith only [wt 0 1 5 (by decide) h₁, wt 0 3 4 (by decide) h₂,
      wt 1 2 3 (by decide) h₃, wt 2 4 5 (by decide) h₄,
      hn 0 2 (by decide), hn 1 4 (by decide), hn 3 5 (by decide)]
  · linarith only [wt 0 1 5 (by decide) h₁, wt 0 3 4 (by decide) h₂,
      wt 1 2 4 (by decide) h₃, wt 2 3 5 (by decide) h₄,
      hn 0 2 (by decide), hn 1 3 (by decide), hn 4 5 (by decide)]
  · linarith only [wt 0 2 3 (by decide) h₁, wt 0 4 5 (by decide) h₂,
      wt 1 2 4 (by decide) h₃, wt 1 3 5 (by decide) h₄,
      hn 0 1 (by decide), hn 2 5 (by decide), hn 3 4 (by decide)]
  · linarith only [wt 0 2 3 (by decide) h₁, wt 0 4 5 (by decide) h₂,
      wt 1 2 5 (by decide) h₃, wt 1 3 4 (by decide) h₄,
      hn 0 1 (by decide), hn 2 4 (by decide), hn 3 5 (by decide)]
  · linarith only [wt 0 2 4 (by decide) h₁, wt 0 3 5 (by decide) h₂,
      wt 1 2 3 (by decide) h₃, wt 1 4 5 (by decide) h₄,
      hn 0 1 (by decide), hn 2 5 (by decide), hn 3 4 (by decide)]
  · linarith only [wt 0 2 4 (by decide) h₁, wt 0 3 5 (by decide) h₂,
      wt 1 2 5 (by decide) h₃, wt 1 3 4 (by decide) h₄,
      hn 0 1 (by decide), hn 2 3 (by decide), hn 4 5 (by decide)]
  · linarith only [wt 0 2 5 (by decide) h₁, wt 0 3 4 (by decide) h₂,
      wt 1 2 3 (by decide) h₃, wt 1 4 5 (by decide) h₄,
      hn 0 1 (by decide), hn 2 4 (by decide), hn 3 5 (by decide)]
  · linarith only [wt 0 2 5 (by decide) h₁, wt 0 3 4 (by decide) h₂,
      wt 1 2 4 (by decide) h₃, wt 1 3 5 (by decide) h₄,
      hn 0 1 (by decide), hn 2 3 (by decide), hn 4 5 (by decide)]

#print axioms four

end RA18.Signs
