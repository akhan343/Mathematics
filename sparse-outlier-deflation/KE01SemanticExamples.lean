import KE01.Uniform
import KE01.StackApplications
import KE01.MaskBarrier
import KE01.ChainCost
import Mathlib.LinearAlgebra.Matrix.Permutation
/-!
Independent client checks for KE-01. These examples verify nonvacuity and
correspondence of the named restricted results. The general KE-01 solver is
outside these statements.
-/
open Matrix Finset KE01
noncomputable section
namespace Audit
variable {n : ℕ}

def weightedPermutation (σ : Equiv.Perm (Fin n)) (f : Fin n → ℝ) : Mat n :=
  σ.permMatrix ℝ * diagonal f

theorem weighted_thin (σ : Equiv.Perm (Fin n)) (f : Fin n → ℝ) :
    Thin (weightedPermutation σ f) 1 := by
  intro j
  apply card_le_one.mpr
  intro i hi z hz
  have aux {a : Fin n} (ha : a ∈ colsOf (weightedPermutation σ f)ᵀ j) : σ a = j := by
    by_contra he
    apply (mem_filter.mp ha).2
    change (σ.permMatrix ℝ * diagonal f) a j = 0
    simp [he]
  exact σ.injective ((aux hi).trans (aux hz).symm)

def permU (σ : Equiv.Perm (Fin n)) : unitaryGroup (Fin n) ℝ :=
  ⟨σ.permMatrix ℝ, by
    constructor <;> rw [star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul] <;> simp⟩

theorem weighted_sv (σ : Equiv.Perm (Fin n))
    (f : Fin n → ℝ) (hf : ∀ i, 0 < f i) (hmono : Antitone f)
    (j : Fin n) : sv (weightedPermutation σ f) j = f j := by
  apply singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    _ f (fun i => (hf i).le) hmono (permU σ) 1 _ j
  simp [weightedPermutation, permU]

theorem weighted_live (σ : Equiv.Perm (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i, 0 < f i) (hmono : Antitone f)
    (k : ℕ) (hk : 2*k < n) {κ ε : ℝ} (he : 0 < ε)
    (ht : f ⟨k, by omega⟩ ≤ κ * f ⟨n-1, by omega⟩) :
    let A := weightedPermutation σ f
    IsUnit A.det ∧ (single n).Valid A 1 ∧ (single n).width A 1 k < n ∧
    sv A k ≤ κ * sv A (n-1) ∧ 0 < ε ∧ ∃ t, sufficient 1 1 κ ε t := by
  refine ⟨?_, single_valid (weighted_thin σ f), ((single n).width_bound _ 1 k).trans_lt
    (by simpa using hk), ?_, he, ?_⟩
  · rw [weightedPermutation, det_mul, det_diagonal]
    apply IsUnit.mul
    · exact isUnit_det_of_left_inverse (ortho_t (permU σ))
    · rw [isUnit_iff_ne_zero]
      exact (prod_pos (fun i _ => hf i)).ne'
  · have h₁ : sv (weightedPermutation σ f) k = f ⟨k, by omega⟩ :=
      weighted_sv σ f hf hmono ⟨k, by omega⟩
    have h₂ : sv (weightedPermutation σ f) (n-1) = f ⟨n-1, by omega⟩ :=
      weighted_sv σ f hf hmono ⟨n-1, by omega⟩
    simpa only [h₁, h₂] using ht
  · unfold sufficient
    apply exists_nat_ge

theorem residual_equiv (A : Mat n) (x b : Vec n) {ε : ℝ} (he : 0 < ε) :
    len2 (A *ᵥ x - b) ≤ ε^2 * len2 b ↔
    Real.sqrt (∑ i, ((A *ᵥ x) i - b i)^2) ≤ ε * Real.sqrt (∑ i, (b i)^2) := by
  rw [len2_sum, len2_sum]
  simp only [Pi.sub_apply]
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg he.le (Real.sqrt_nonneg _)),
    mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

theorem joint_identity {m r : ℕ} (B : Stack.Rect m n) (F : Stack.Rect r n)
    {u : ℝ} (hu : 0 ≤ u) : Stack.Joint B F (1 : Mat n) u := by
  intro y z w a
  rw [one_mulVec]
  have ha : 0 ≤ a := mul_nonneg hu (add_nonneg (len2_nonneg _) (len2_nonneg _))
  constructor <;> linarith [len2_nonneg w]
/-- One fixed iteration count works for every right-hand side. -/
theorem weighted_solve (σ : Equiv.Perm (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i, 0 < f i) (hmono : Antitone f)
    (k : ℕ) (hk : 2*k < n) {κ ε : ℝ} (he : 0 < ε)
    (ht : f ⟨k, by omega⟩ ≤ κ * f ⟨n-1, by omega⟩) :
    let A := weightedPermutation σ f
    ∃ t, sufficient 1 1 κ ε t ∧ ∀ b : Vec n,
      let y := Cubic.reference A b 1 k t
      Real.sqrt (∑ i, ((A *ᵥ y.val) i - b i)^2) ≤ ε * Real.sqrt (∑ i, (b i)^2) ∧
      y.ops ≤ Cubic.total n (nnz A) 1 k t := by
  obtain ⟨hA,_,_,htail,_,t,hiter⟩ := weighted_live σ f hf hmono k hk he ht
  exact ⟨t,hiter,fun b =>
    And.imp_left (residual_equiv _ _ _ he).mp
      (Cubic.reference_spec hA (weighted_thin σ f) htail he hiter b)⟩

/-- The explicit solver theorem gives the ordinary relative residual, with
the original quantifier over right hand sides, also for nonsymmetric inputs. -/
theorem weighted_uniform (σ : Equiv.Perm (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i, 0 < f i) (hmono : Antitone f)
    (k : ℕ) (hk : 2*k < n) {κ ε : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (hc : 1 ≤ κ) (hck : κ ≤ k)
    (ht : f ⟨k, by omega⟩ ≤ κ * f ⟨n-1, by omega⟩) :
    let A := weightedPermutation σ f
    ∀ b : Vec n, let y := Cubic.reference A b 1 k (Cubic.steps n 1 κ ε);
      Real.sqrt (∑ i, ((A *ᵥ y.val) i - b i)^2) ≤ ε * Real.sqrt (∑ i, (b i)^2) ∧
      (y.ops:ℝ) ≤ 4608 * (1 + Real.log (n / ε)) * ((k:ℝ)^3 + nnz A * κ) := by
  obtain ⟨hA,_,_,htail,_,_,_⟩ := weighted_live σ f hf hmono k hk he ht
  intro A b y
  have h := Cubic.sparse_solver hA (weighted_thin σ f) le_rfl (by omega) (by omega)
    hc hck htail he he' b
  exact ⟨(residual_equiv _ _ _ he).mp h.1, by simpa [A,y] using h.2⟩

/-- At shift 1 and comparison 1/2, no fixed multiple of k bounds the
score mass of all admissible row/column union masks on the block family. -/
theorem mask_nonuniform (k : ℕ) (hk : 0 < k) (H : ℝ) :
    ∃ d : ℕ, 2 ≤ d ∧ k < k*d ∧ ∃ A : Mat (k*d),
      IsUnit A.det ∧ nnz A = k*d^2 ∧ sv A k = 1 ∧ sv A (k*d-1) = 1 ∧
      ∀ (R C : Finset (Fin (k*d))),
        (∀ x, Stack.ridge A 1 x / 2 ≤ Stack.ridge (MaskBarrier.retain A R C) 1 x) →
        H*k < ∑ i, Stack.score (MaskBarrier.retain A R C) 1 i := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max 4 (40*H))
  obtain ⟨hd₄,hH⟩ := max_lt_iff.mp hd
  have hd₂ : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith)
  have hkd : k < k*d := by nlinarith
  obtain ⟨hu,hn,hk',he,hbarrier⟩ := MaskBarrier.block_family hk hd₂
  refine ⟨d,hd₂,hkd,_,hu,hn,hk',he,fun R C h => ?_⟩
  have hscale : 1 ≤ 1 / 2 * (d:ℝ) / 2 := by linarith
  refine lt_of_lt_of_le ?_ (hbarrier (1/2) 1 R C (by norm_num) (by norm_num) hscale ?_)
  · push_cast
    linarith [mul_lt_mul_of_pos_right hH (by positivity : (0:ℝ) < k)]
  · intro x
    simpa only [one_div, inv_mul_eq_div] using h x

def coin : Stack.History Bool where
  mass _ := 1/2
  nn _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

theorem normalized : coin.avg (fun _ => 1) = 1 ∧ coin.avg Stack.bit = 1/2 := by
  norm_num [coin, Stack.History.avg, Stack.bit, Fintype.sum_bool]

def scaling (n : ℕ) (s : Bool) : Vec n := fun _ => if s then Real.sqrt 2 else 0

/-- A normalized row draw and an independent column draw, each selecting a
complete block or nothing. No concentration property is claimed. -/
theorem positive_history (A : Mat n) (hn : 0 < n) :
    coin.avg (fun r => coin.avg (fun c =>
      (nnz (diagonal (scaling n r) * A * diagonal (scaling n c)) : ℝ))) ≤
      (nnz A : ℝ) / 2 := by
  have hw (i : Fin n) : coin.avg (fun a => (scaling n a i)^2) ≤ 1 := by
    norm_num [Stack.History.avg, scaling, coin, Fintype.sum_bool, Real.sq_sqrt]
  have hl := Stack.expected_entries (A := A) (k := 1) (d := n) (Y := A) (R := A) hn
    (Or.inl (by simp)) (Or.inl rfl) (Or.inl rfl)
    coin (fun _ => coin) (fun s _ => s) (fun _ t _ => t)
    hw hw (u := 1) (v := 1) (a := 0) (f := 1/2) (g := 0) (j := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by simpa using normalized.2.le)
    (fun _ _ => by simpa using normalized.2.le)
    (scaling n) (fun _ => scaling n)
    (by intros; simp_all [scaling]) (by intros; simp_all [scaling])
  simpa [div_eq_mul_inv,mul_comm] using hl

/-- A positive-cost one-edge instance of the numerical implication. -/
theorem chain_witness :
    let δ := ChainCost.delta (2/3)
    (1:ℝ) ≤ (1 + 1:ℝ) * 1 *
      (4^26 + (4:ℝ)^((1:ℝ)/2+δ) * 4^((12:ℝ)+25/(4*δ))) *
        (16*1 + 1^(3:ℝ)) := by
  intro δ
  have he := ChainCost.chain_regime (B:=4) (R:=4) (n:=16) (N:=16)
    (k:=1) (A:=1) (κ:=1) (η:=2/3) (ω:=3) (T:=1)
    (w:=fun _ => 1) (t:=fun _ => 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [show Real.sqrt 16 = 4 by norm_num])
    (by
      intro i hi
      obtain rfl : i = 0 := by omega
      norm_num [ChainCost.rho,show Real.sqrt 4 = 2 by norm_num])
    (by
      intro i hi
      obtain rfl : i = 0 := by omega
      norm_num)
    (by norm_num)
  simpa [δ] using he

end Audit
#print axioms Audit.chain_witness
#print axioms Audit.positive_history
#print axioms Audit.mask_nonuniform
#print axioms Audit.weighted_uniform
#print axioms Audit.weighted_solve
#print axioms Audit.weighted_live
#print axioms Audit.residual_equiv
#print axioms Audit.joint_identity
