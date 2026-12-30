import KE01.CoreSize
/-! # Charging a two-moment construction with a rounded core solve -/
noncomputable section
open Matrix Finset
namespace KE01.Quadratic
open Power Stack Radix
variable {n k r L j : ℕ} {u : ℝ}

/-- The last inverse argument is computed once. Keep its packed columns
and factored action for every probe and the final solve. -/
def assemble (A : Mat n) (k L j : ℕ) (u : ℝ) (w : FastEmbed.Ω n)
    (D : Work (Mat (FastEmbed.width n k L))) :
    Work (Vec n → Work (Vec n)) :=
  let Y := input j A
  let R := PowerApply.sketch n k L w
  let H := core L j Y.val.1 R u
  let d := prepare (2*L) D.val
  let J := factor L Y.val.2 R u
  ⟨Radix.correction (2*L) J d.val u,Y.ops+H.ops+d.ops+D.ops⟩

private theorem setup_aux {N M d : ℕ} (hL : 1 ≤ L) (hj : j ≤ L) (hN : 1 ≤ N)
    (hM : M ≤ N) (hd : d ≤ 2*N) (hr : r ≤ 2*N) :
    N*(scalarCost 0 (j+2)+2)+(j+2) + coreBudget L j M ((L+1)*d) r +
      100000*(2*L)^2*(1+r*r) ≤ 10^8*L^2*(N+r^2) := by
  have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have h1 : L^2 ≤ L^2*N := Nat.le_mul_of_pos_right _ hN
  have h2 : N ≤ L^2*N := Nat.le_mul_of_pos_left _ (hL.trans hp)
  have h3 := Nat.mul_le_mul_right N hp
  have h4 := Nat.mul_le_mul_right N hj
  have h5 := Nat.mul_le_mul_left L hM
  have h6 := Nat.mul_le_mul_left L hd
  have h7 : r^2 ≤ L^2*r^2 := Nat.le_mul_of_pos_left _ (hL.trans hp)
  have h8 := Nat.zero_le (r^2)
  unfold scalarCost coreBudget collectBudget
  linarith

private theorem action_aux {N M d : ℕ} (hL : 1 ≤ L) (hn0 : 0 < n) (hN : n ≤ N)
    (hM : M ≤ N) (hd : d ≤ 2*N) (hr : r ≤ 2*N) :
    2*(2*M+(10*L*(4*M+n+2)+(L+1)*d)) + 100000*(2*L)^2*(1+r+r) + 7*n+3 ≤
      10^8*L^2*N := by
  have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have h1 : L^2 ≤ L^2*N := Nat.le_mul_of_pos_right _ (hn0.trans_le hN)
  have h2 : N ≤ L^2*N := Nat.le_mul_of_pos_left _ (hL.trans hp)
  have h3 := Nat.mul_le_mul_right N hp
  have h4 := Nat.mul_le_mul_left L hN
  have h5 := Nat.mul_le_mul_left L hM
  have h6 := Nat.mul_le_mul_left L hd
  have h7 := Nat.mul_le_mul_left (L^2) hr
  linarith

variable (A : Mat n) (k : ℕ) (w : FastEmbed.Ω n) (u : ℝ)
  (D : Work (Mat (FastEmbed.width n k L)))

theorem setup_charge (hL : 1 ≤ L) (hj : j ≤ L) (hn : n ≤ 2^L)
    (hn0 : 0 < n) (hN : n ≤ nnz A) :
    (assemble A k L j u w D).ops ≤ 10^8*L^2*(nnz A+(FastEmbed.width n k L)^2) + D.ops := by
  let Y := input j A
  let R := PowerApply.sketch n k L w
  let r := FastEmbed.width n k L
  let H := core L j Y.val.1 R u
  let Z := prepare (2*L) D.val
  have h1 : 1 ≤ nnz A := hn0.trans_le hN
  have hd := (FastEmbed.order_linear hn0).trans (Nat.mul_le_mul_left 2 hN)
  have hr : r ≤ 2*nnz A := (min_le_left _ _).trans hd
  have he : H.ops ≤ coreBudget L j (nnz (integerize j A).val)
      ((L+1)*FastEmbed.order n) r := (core_spec hL hj hn (integerize_fits j A) k w u).2
  have h0 : Y.ops+H.ops+Z.ops ≤ 10^8*L^2*(nnz A+r^2) :=
    (Nat.add_le_add (Nat.add_le_add (integerize_ops j A) he)
      (prepare_cost (by omega : 1 ≤ 2*L) _)).trans (setup_aux hL hj h1 (integerize_nnz j A) hd hr)
  exact Nat.add_le_add_right h0 _

theorem action_charge (hL : 1 ≤ L) (j : ℕ) (hn : n ≤ 2^L)
    (hn0 : 0 < n) (hN : n ≤ nnz A) (x : Vec n) :
    ((assemble A k L j u w D).val x).ops ≤ 10^8*L^2*nnz A := by
  let C := (input j A).val.2
  let R := PowerApply.sketch n k L w
  let d := (prepare (2*L) D.val).val
  have hv := PowerApply.sketch_valid k hn w
  obtain ⟨hv',_,hc⟩ := factor_spec L C hv u
  have hd := (FastEmbed.order_linear hn0).trans (Nat.mul_le_mul_left 2 hN)
  have hr : FastEmbed.width n k L ≤ 2*nnz A := (min_le_left _ _).trans hd
  have hm : nnz C ≤ nnz A := by
    unfold C
    rw [input_val]
    exact (scaled_nnz _ _).trans (integerize_nnz _ _)
  have hc' := correction_cost (by omega : 1 ≤ 2*L) hv' d u x
  rw [hc] at hc'
  exact hc'.trans (action_aux hL hn0 hN hm hd hr)


theorem absorb {N k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hr : r ≤ 10^20*(k+1)*L^8) :
    10^8*L^2*(N+r^2) + 10^10*(100000*L^2)^3*(1+r^2) ≤
    10^70*L^22*(N+k^2) := by
  have hh : r ≤ 10^20*(2*k)*L^8 := hr.trans (by gcongr; omega)
  have hb : N + r^2 ≤ 10^41*L^16*(N+k^2) := by
    rw [mul_add (10^41*L^16)]
    refine Nat.add_le_add (Nat.le_mul_of_pos_left _ (by positivity)) ?_
    refine (Nat.pow_le_pow_left hh 2).trans ?_
    calc
      _ = (4*10^40)*(L^16*k^2) := by ring
      _ ≤ _ := by rw [mul_assoc (10^41)]; gcongr; norm_num
  have ha : 1+r^2 ≤ 10^41*L^16*(N+k^2) := (Nat.add_le_add_right hN _).trans hb
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ ha)).trans ?_
  rw [← add_mul, ← mul_assoc]
  apply Nat.mul_le_mul_right
  have h2 : L^2 ≤ L^6 := Nat.pow_le_pow_right hL (by decide)
  calc
    _ ≤ 10^8*L^6*(10^41*L^16) + 10^10*(100000*L^2)^3*(10^41*L^16) := by
      rw [add_mul]; gcongr
    _ = (10^49 + 10^66)*L^22 := by ring
    _ ≤ _ := by gcongr; norm_num

end KE01.Quadratic
