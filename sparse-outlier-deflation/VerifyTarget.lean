import KE01.Main
import KE01.Resolution
import KE01.ArithmeticExample
noncomputable section
open Matrix Finset KE01 KE01.TracePower KE01.PowerApply
open scoped Classical
namespace Audit
variable {n k L : ℕ} {κ ε : ℝ}

theorem tape (p : Early.Params n) :
    bitCount n p.k p.L + 1000*p.L*n ≤ PackedOuter.overhead p := by
  have h (i : Fin (FastEmbed.order n)) : wordLengths n p.k p.L i ≤ p.L :=
    (depth_spec _ _).1
  have hb : bitCount n p.k p.L ≤ (2*p.L+1)*FastEmbed.order n := by
    unfold bitCount
    refine (Nat.add_le_add_left (sum_le_sum (fun i _ => Nat.mul_le_mul_left 2 (h i))) _).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    ring
  unfold PackedOuter.overhead
  omega

theorem pushforward (p : Early.Params n) (f : PackedOuter.Draw p → ℝ) :
    (PackedOuter.law p).avg f =
      ∑ w : Tape n p.k p.L, tapeMass w *
      (KE01.Stack.draws (1000*p.L) n).avg (fun z => f (draw w,z)) := by
  rw [PackedOuter.law, branch_avg]
  exact (draw_avg p.k p.L (fun y =>
    (KE01.Stack.draws (1000*p.L) n).avg (fun z => f (y,z)))).symm

theorem sparse_support (A : Mat n) :
    (∀ i j h, (encode A).value i j h ≠ 0) ∧ (encode A).entries = nnz A := by
  have h : ∀ i j h, (encode A).value i j h ≠ 0 := by
    intro i j h
    exact (mem_filter.mp h).2
  exact ⟨h, ((encode A).count h).symm.trans (by rw [encode_mat])⟩

theorem normalize_sparse (c : Coordinates n n) (hn : 0 < n) (t : ℝ) (ht : 0 ≤ t) :
    (normalizer c.mat hn)⁻¹ ≤ t ↔ ∀ i j h, |c.value i j h| ≤ t := by
  rw [normalizer,inv_inv]
  erw [Finset.sup'_le_iff]
  constructor
  · intro hb i j h
    simpa [Coordinates.mat,h] using
      hb (i,j) (mem_univ _)
  · rintro hb ⟨i,j⟩ _
    by_cases h : j ∈ c.slot i
    · simpa [Coordinates.mat,h] using hb i j h
    · simpa [Coordinates.mat,h] using ht

theorem clocks (p : Early.Params n) :
    Refine.rounds (Doubling.lo p.κ) 256 ≤ p.L + 8 := by
  obtain ⟨h1,h2⟩ := Doubling.ends p.d.bound
  rw [Refine.rounds_le h1 h2.le]
  have hk : p.κ ≤ 2^p.L := p.small.trans (by exact_mod_cast p.d.hkn.le.trans p.dim)
  have hh := pow_le_pow_left₀ (zero_le_one.trans p.d.bound) hk 2
  have hn := zero_lt_one.trans_le p.d.bound
  rw [Doubling.lo, ← mul_div_assoc, le_div_iff₀ (by positivity),pow_add,
    show (4:ℝ)^p.L = (2^p.L)^2 by rw [← pow_mul,mul_comm, pow_mul]; norm_num]
  linarith only [hh]

theorem cubic_client (A : Mat n) (b : Vec n) (hk : k < n) (ha : IsUnit A.det)
    (hκ : 1 ≤ κ) (ht : sv A k / sv A (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ r : Metered n,
      (99:ℝ)/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧
        norm₂ (A *ᵥ x - b) ≤ ε * norm₂ b) ∧
      r.Within (workConstant 3 2 *
        (1 + Real.log ((n:ℝ) * (sv A 0 / sv A (n-1)) / ε))^(logExponent 3) *
        ((nnz A:ℝ)*κ + (k:ℝ)^(3:ℝ))) := by
  obtain ⟨hc,hs⟩ := sparse_support A
  have H := sparse_outlier_deflation Arithmetic.Example.cubic (by norm_num)
    (encode A) hc b hk (by simpa using ha) hκ (by simpa using ht) he he'
  refine ⟨solveKE01 Arithmetic.Example.cubic (encode A) b hk (by simpa using ha) hκ (by simpa using ht) he he', ?_⟩
  simpa only [encode_mat,hs] using H.2

#print axioms tape
#print axioms pushforward
#print axioms normalize_sparse
#print axioms clocks
#print axioms cubic_client
#print axioms KE01.sparse_outlier_deflation
end Audit

namespace Audit
open KE01.TracePower.PackedOuter

/-- Read the public theorem back using an arbitrary nonsingular matrix,
unfolding both the Euclidean norm and singular values. The witness is
the actual sparse algorithm on its nonzero entries. -/
theorem target {n k : ℕ} {κ ε ω : ℝ} (hω : 2 < ω)
    (A : Mat n) (b : Vec n) (hk : k < n) (ha : IsUnit A.det) (hκ : 1 ≤ κ)
    (ht : (toEuclideanLin A).singularValues k /
      (toEuclideanLin A).singularValues (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    let T := (10:ℝ)^14 * 10^70 * 13^26 *
      (1+Real.log ((n:ℝ)*((toEuclideanLin A).singularValues 0 /
        (toEuclideanLin A).singularValues (n-1))/ε))^26 *
      ((nnz A:ℝ)*κ + (k:ℝ)^ω)
    ∃ r : CoinTree n, 99/100 ≤ r.run.erase.mass (fun z =>
      Real.sqrt (∑ i, ((A *ᵥ z.getD 0) i - b i)^2) ≤ ε * Real.sqrt (∑ i, (b i)^2)) ∧
      r.run.Within T ∧ r.BitsWithin T := by
  obtain ⟨hc,hs⟩ := sparse_support A
  have hu : IsUnit (encode A).mat.det := by rwa [encode_mat]
  have hr : sv (encode A).mat k / sv (encode A).mat (n-1) ≤ κ := by
    rw [encode_mat]
    exact ht
  refine ⟨sparseSolve (encode A) b hk hu hκ hr he he', ?_⟩
  have h := KE_01 hω (encode A) hc b hk hu hκ hr he he'
  simpa only [encode_mat, hs, norm₂, Pi.sub_apply, sv,uniformConstant] using h

#print axioms target
#check KE01.KE_01
#check KE01.quadratic_solver
end Audit
