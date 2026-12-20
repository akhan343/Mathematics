module
public import AC11.Rooks

@[expose] public section
namespace AC11
open Finset
noncomputable section
variable {n : ℕ}

def pop (n : ℕ) := (Nat.digits 2 n).sum

theorem pop_bound (n : ℕ) : 2 ^ pop n ≤ n+1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · simp [pop,h]
    have hpos : 0 < n := Nat.pos_of_ne_zero h
    have ih' := ih (n/2) (by omega)
    rw [show pop n = n%2 + pop (n/2) by
          simp only [pop, Nat.digits_def' (by decide : 1 < 2) hpos, List.sum_cons], pow_add]
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h | h <;> rw [h] <;> norm_num <;> omega

theorem pop_le (n : ℕ) : pop n ≤ level n :=
  Nat.le_log_of_pow_le (by decide) (pop_bound n)

theorem level_le (n : ℕ) : level n ≤ n := Nat.le_of_lt_succ (Nat.log_lt_self 2 n.succ_ne_zero)

theorem level_mono {m n : ℕ} (h : m ≤ n) : level m ≤ level n :=
  Nat.log_mono_right (Nat.succ_le_succ h)

theorem pop_full {k m : ℕ} (h : m+1 = 2^k) : pop m = k := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero] at h
    simp [pop,show m = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at h
    have hp : 0 < m := by omega
    have hd := ih (m := m/2) (by omega)
    rw [show pop m = m%2 + pop (m/2) by
          simp only [pop, Nat.digits_def' (by decide : 1 < 2) hp, List.sum_cons], hd]
    omega

theorem coeff_order {n j t : ℕ} (hj : j ≤ n) :
    (2 : ℤ)^t ∣ coeff n j ↔ t ≤ n - pop (n-j) := by
  have hfac : (n-j).factorial.factorization 2 = n-j-pop (n-j) := by
    simpa [pop] using Nat.sub_one_mul_factorization_factorial (n := n-j) Nat.prime_two
  have hp := (pop_le (n-j)).trans (level_le _)
  rw [coeff, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  change (2 : ℕ)^t ∣ 2^j * (n-j).factorial ↔ _
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (by positivity),
      Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _), Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization_self, mul_one,hfac]
  omega

theorem coeff_dvd {n j : ℕ} (h : j ≤ n) : q n ∣ coeff n j := by
  rw [q,coeff_order h]
  exact Nat.sub_le_sub_left ((pop_le _).trans (level_mono (Nat.sub_le n j))) _

theorem q_pos (n : ℕ) : 0 < q n := pow_pos (by decide) _

theorem divisibility {A : Mat n} (h : Sign A) : q n ∣ per A := by
  rw [← recover h, rook_formula]
  exact dvd_sum fun j hj => dvd_mul_of_dvd_left
    (coeff_dvd (Nat.le_of_lt_succ (mem_range.mp hj))) _

theorem lower_bound {A : Mat n} (h : Sign A) (hp : 0 < per A) : q n ≤ per A :=
  Int.le_of_dvd hp (divisibility h)

theorem minimum_iff (n : ℕ) :
    IsLeast (positiveValues n) (q n) ↔ ∃ A : Mat n, Sign A ∧ per A = q n := by
  constructor
  · exact fun h => h.1.2
  · rintro h
    refine ⟨⟨q_pos n,h⟩,?_⟩
    rintro x ⟨hp,A,hA,rfl⟩
    exact lower_bound hA hp

def lead (B : Mat n) : ℤ :=
  ∑ j ∈ range (n+1), if pop (n-j) = level n then rooks B j else 0

theorem coeff_congruence {j : ℕ} (hj : j ≤ n) :
    2*q n ∣ coeff n j - q n * (if pop (n-j) = level n then (1 : ℤ) else 0) := by
  have hm : pop (n-j) ≤ level n := (pop_le _).trans (level_mono (Nat.sub_le n j))
  have he : 2*q n = 2^(expQ n + 1) := by rw [q, pow_succ,mul_comm]
  split
  · next hp =>
    have hnd : ¬ 2*q n ∣ coeff n j := by
      rw [he, coeff_order hj,hp,expQ]
      omega
    obtain ⟨u,hu⟩ := coeff_dvd hj
    have hn : ¬ 2 ∣ u := by
      intro h
      apply hnd
      rw [mul_comm,hu]
      exact mul_dvd_mul_left _ h
    have hd : 2 ∣ u-1 := by omega
    rw [hu, ← mul_sub, mul_comm 2]
    exact mul_dvd_mul_left _ hd
  · next hp =>
    rw [mul_zero, sub_zero, he, coeff_order hj,expQ]
    have := level_le n
    omega

/-- Exact parity test for the normalized permanent, expressed without division. -/
theorem parity (B : Mat n) : 2*q n ∣ per (board B) - q n * lead B := by
  rw [rook_formula,lead,mul_sum,← sum_sub_distrib]
  apply dvd_sum
  intro j hj
  have hh := dvd_mul_of_dvd_left (coeff_congruence (Nat.le_of_lt_succ (mem_range.mp hj))) (rooks B j)
  simpa only [coeff,sub_mul,mul_assoc,ite_mul,one_mul,zero_mul] using hh

theorem normalized_parity {A : Mat n} (h : Sign A) :
    2 ∣ per A / q n - lead (negatives A) := by
  have hh := parity (negatives A)
  rw [recover h,mul_comm 2] at hh
  apply (mul_dvd_mul_iff_left (q_pos n).ne').mp
  rw [mul_sub,Int.mul_ediv_cancel' (divisibility h)]
  exact hh

theorem empty_rooks (B : Mat n) : rooks B 0 = 1 := by
  have ht : (univ.filter fun s : Finset (Fin n) => s.card = 0) = {∅} := by
    ext; simp
  rw [rooks,ht,sum_singleton,rowRooks]
  simp [weight]

theorem full_lead (B : Mat n) (h : n+1 = 2^(level n)) : lead B = 1 := by
  rw [lead,sum_eq_single 0]
  · simp [pop_full h,empty_rooks]
  · intro j hj hn
    apply ite_eq_right
    intro he
    have hb := pop_bound (n-j)
    rw [he,← h] at hb
    have := mem_range.mp hj
    omega
  · simp

def Sharp (A : Mat n) : Prop := ¬ 2*q n ∣ per A

theorem boundary_sharp {A : Mat n} (hA : Sign A) (h : n+1 = 2^(level n)) :
    Sharp A := by
  have hh := parity (negatives A)
  rw [recover hA, full_lead _ h,mul_one] at hh
  intro hd
  have hl : 2*q n ≤ q n := Int.le_of_dvd (q_pos n) (by
    simpa only [sub_sub_cancel] using dvd_sub hd hh)
  have := q_pos n
  omega

end
end AC11
