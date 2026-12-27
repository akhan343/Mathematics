module
public import RA18.Eliminate
@[expose] public section
/-! A convergent sequence of scaled eigenvalues of an integer polynomial
matrix supplies a nonzero integer polynomial vanishing at the limit. The
outer variable of the determinant is the regularization parameter. -/
open Matrix Finset Polynomial Filter Topology
noncomputable section
namespace RA18.Penalty

abbrev Bi := Polynomial (Polynomial ℤ)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def pencil (B : Matrix κ κ ℤ[X]) (L : ℕ) : Matrix κ κ Bi :=
  Matrix.of fun i j => (if i = j then C X * X ^ L else 0) - Polynomial.map C (B i j)

def eliminant (B : Matrix κ κ ℤ[X]) (L : ℕ) : Bi := (pencil B L).det

lemma eliminant_ne (B : Matrix κ κ ℤ[X]) (L : ℕ) : eliminant B L ≠ 0 := by
  let e : Bi →+* ℤ[X] := evalRingHom 1
  have he : e.mapMatrix (pencil B L) = (B.map (eval 1)).charmatrix := by
    ext i j : 2
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,pencil,Matrix.of_apply,map_sub]
    have hm : e (Polynomial.map C (B i j)) = C (eval 1 (B i j)) := by
      change eval 1 _ = _
      simp
    rw [hm,Matrix.charmatrix_apply,diagonal_apply,Matrix.map_apply]
    by_cases h : i=j <;> simp [h,e]
  intro hz
  have hh := congrArg e hz
  rw [eliminant,RingHom.map_det,he,map_zero] at hh
  exact (B.map (eval 1)).charpoly_monic.ne_zero hh

lemma eliminant_vanish (B : Matrix κ κ ℤ[X]) (L : ℕ) (t y : ℝ) (x : κ → ℝ)
    (hx : x ≠ 0) (he : B.map (ev t) *ᵥ x = (t^L*y) • x) :
    eval₂ (ev y) t (eliminant B L) = 0 := by
  let e := eval₂RingHom (ev y) t
  have hh : e.mapMatrix (pencil B L) = (t^L*y) • (1 : Matrix κ κ ℝ) - B.map (ev t) := by
    ext i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,pencil,Matrix.of_apply,map_sub]
    have hm : e (Polynomial.map C (B i j)) = ev t (B i j) := by
      change eval₂ (ev y) t _ = _
      rw [eval₂_map]
      exact congrArg (fun a : ℤ →+* ℝ => eval₂ a t (B i j))
        (Subsingleton.elim _ (Int.castRingHom ℝ))
    have hk : e (C X * X ^ L) = t^L*y := by
      rw [map_mul,map_pow]
      change eval₂ (ev y) t (C X) * (eval₂ (ev y) t X)^L = _
      rw [eval₂_C,eval₂_X,mul_comm,ev_X]
    rw [hm]
    by_cases h : i=j <;> simp [h,hk]
  change e _ = 0
  rw [eliminant,RingHom.map_det,hh]
  exact exists_mulVec_eq_zero_iff.mp ⟨x,hx,by rw [sub_mulVec,smul_mulVec,one_mulVec,he,sub_self]⟩

/-- Divide out the lowest power of the outer variable term by term. -/
def stripped (p : Bi) (t y : ℝ) : ℝ :=
  ∑ i ∈ p.support, ev y (p.coeff i) * t^(i-p.natTrailingDegree)

lemma stripped_vanish (p : Bi) {t y : ℝ} (ht : t ≠ 0)
    (he : eval₂ (ev y) t p = 0) : stripped p t y = 0 := by
  apply (mul_eq_zero.mp _).resolve_right (pow_ne_zero p.natTrailingDegree ht)
  calc
    stripped p t y * t ^ p.natTrailingDegree = eval₂ (ev y) t p := by
      rw [stripped,Finset.sum_mul,eval₂_eq_sum,Polynomial.sum_def]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel (natTrailingDegree_le_of_mem_supp _ hi)]
    _ = 0 := he

lemma stripped_zero {p : Bi} (hp : p ≠ 0) (y : ℝ) :
    stripped p 0 y = ev y p.trailingCoeff := by
  rw [stripped,sum_eq_single_of_mem p.natTrailingDegree
    (natTrailingDegree_mem_support_of_ne_zero hp)]
  · simp [trailingCoeff]
  intro i hi hn
  have hh := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp _ hi) (Ne.symm hn)
  rw [zero_pow (Nat.sub_pos_of_lt hh).ne',mul_zero]

lemma trailing_root {p : Bi} (hp : p ≠ 0) (t y : ℕ → ℝ) (v : ℝ)
    (ht : ∀ n, t n ≠ 0) (ht0 : Tendsto t atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 v))
    (he : ∀ n, eval₂ (ev (y n)) (t n) p = 0) : ev v p.trailingCoeff = 0 := by
  have hl : Tendsto (fun n => stripped p (t n) (y n)) atTop (𝓝 (stripped p 0 v)) := by
    unfold stripped
    refine tendsto_finsetSum _ fun i _ => ?_
    have hc := ((Polynomial.continuous_eval₂ (p.coeff i) (Int.castRingHom ℝ)).tendsto v).comp hy
    exact hc.mul (ht0.pow _)
  have hz : (fun n => stripped p (t n) (y n)) = fun _ => 0 :=
    funext fun n => stripped_vanish p (ht n) (he n)
  rw [hz,stripped_zero hp] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

/-- An integer polynomial witnessing algebraicity of the limiting eigenvalue. -/
def output (B : Matrix κ κ ℤ[X]) (L : ℕ) : ℤ[X] := (eliminant B L).trailingCoeff

theorem output_correct (B : Matrix κ κ ℤ[X]) (L : ℕ) (t y : ℕ → ℝ) (v : ℝ)
    (ht : ∀ n, t n ≠ 0) (ht0 : Tendsto t atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 v))
    (h : ∀ n, ∃ x : κ → ℝ, x ≠ 0 ∧ (B.map (ev (t n))) *ᵥ x = ((t n)^L * y n) • x) :
    output B L ≠ 0 ∧ ev v (output B L) = 0 := by
  have hp := eliminant_ne B L
  refine ⟨trailingCoeff_ne_zero.mpr hp,trailing_root hp t y v ht ht0 hy ?_⟩
  intro n
  obtain ⟨x,hx,hx'⟩ := h n
  exact eliminant_vanish B L _ _ x hx hx'

#print axioms output_correct
end RA18.Penalty
