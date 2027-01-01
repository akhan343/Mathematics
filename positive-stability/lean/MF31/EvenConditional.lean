module
public import MF31.Conditional
public import MF31.EvenCoeff
import all MF31.Deletion
import all MF31.Row
import all MF31.OddCoeff

/-!
# Conditional inequalities for even orders

In the parity class of the leading term, subtracting off a row
contribution would change the leading coefficient. Instead, enlarge
the row contribution by an arbitrarily large factor. Only finitely many
points on the imaginary axis restrict this deformation.
-/

@[expose] public section
namespace MF31.Conditional
open Matrix Polynomial ComplexConjugate FOWTCert Deletion Spectral
noncomputable section
variable {n : ℕ}

private def reflPart (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  C ((-1:ℝ)^n) * p.comp (C (-1) * X)

private theorem refl_axis (n : ℕ) (p : ℝ[X]) (y : ℝ) :
    aeval (Complex.I*y) (reflPart n p) =
      ((-1 : ℂ)^n)*conj (aeval (Complex.I*y) p) := by
  rw [reflPart,map_mul,aeval_C,aeval_comp,← aeval_conj]
  simp

private theorem nonzero_diff (p : ℝ[X]) (hn : 0 < n) (h : 0 < p.coeff (n-1)) :
    p-reflPart n p ≠ 0 := by
  have ho : Odd (n+(n-1)) := by rw [Nat.odd_iff];omega
  intro he
  have he' := congrArg (fun P : ℝ[X] => P.coeff (n-1)) he
  simp only [reflPart,coeff_sub,coeff_C_mul,comp_C_mul_X_coeff,coeff_zero] at he'
  rw [mul_left_comm,← pow_add,ho.neg_one_pow] at he'
  linarith

private theorem same_axis {u v s : ℂ} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : s = 1 ∨ s = -1)
    (hh : u = s * conj u → 0 < (v*conj u).re) :
    ((1:ℂ)-t)*u + t*(u+v-(1/2)*(v-s*conj v)) ≠ 0 := by
  intro he
  have e : u + t/2*(v+s*conj v) = 0 := by linear_combination he
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  rcases hs with rfl|rfl
  · simp [Complex.mul_re,Complex.mul_im] at er ei
    have h := hh (by apply Complex.ext <;> simp [ei])
    simp [Complex.mul_re,ei] at h
    have ht' := mul_nonneg ht.1 (sq_nonneg v.re)
    have hx : u.re = -(t*v.re) := by linarith
    rw [hx] at h
    nlinarith
  · simp [Complex.mul_re,Complex.mul_im] at er ei
    have h := hh (by apply Complex.ext <;> simp [er])
    simp [Complex.mul_re,er] at h
    have ht' := mul_nonneg ht.1 (sq_nonneg v.im)
    have hx : u.im = -(t*v.im) := by linarith
    rw [hx] at h
    nlinarith

private def raise (n : ℕ) (p v : ℝ[X]) : ℝ[X] := splice n (p+v) v

private theorem raise_hurwitz {p v : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = n)
    (hs : IsHurwitz p) (hv : v.natDegree < n)
    (hx : ∀ y : ℝ, let z := Complex.I * y
                   aeval z p = aeval z (reflPart n p) →
                   0 < (aeval z v * conj (aeval z p)).re) :
    (raise n p v).Monic ∧ (raise n p v).natDegree = n ∧ IsHurwitz (raise n p v) := by
  have hd' : (p+v).natDegree = n := by
    rw [natDegree_add_eq_left_of_natDegree_lt (hv.trans_eq hd.symm),hd]
  have hm' : (p+v).Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one n hd'.le
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt hv,add_zero]
    simpa only [hd] using hm.coeff_natDegree
  obtain ⟨h₁,h₂⟩ := splice_monic hm' hd' hv.le
  refine ⟨h₁,h₂,(segment hm h₁ hd h₂ ?_).mp hs⟩
  intro t ht y
  have hf : (-1:ℂ)^n = 1 ∨ (-1:ℂ)^n = -1 := by
    rcases Nat.even_or_odd n with hn|hn <;> simp [hn.neg_one_pow]
  change ((1:ℂ)-t)*aeval (Complex.I*y) p +
    t*aeval (Complex.I*y) (p+v-C (1/2)*(v-reflPart n v)) ≠ 0
  rw [map_sub,map_add,map_mul,aeval_C,map_sub,refl_axis]
  have h := hx y
  dsimp only at h
  rw [refl_axis] at h
  simpa using same_axis ht hf h

private theorem enlarge {p r : ℝ[X]} (hn : 0 < n)
    (hp : 0 < p.coeff (n-1))
    (h : ∀ y : ℝ, let z := Complex.I * y
                  0 < (aeval z r * conj (aeval z p)).re)
    (b : ℝ[X]) :
    ∃ t : ℝ, 0 < t ∧ ∀ y : ℝ, let z := Complex.I * y
      aeval z p = aeval z (reflPart n p) →
      0 < (aeval z (C t * r + b) * conj (aeval z p)).re := by
  classical
  let S := (p - reflPart n p).aroots ℂ
  let f (z : ℂ) := (aeval z r * conj (aeval z p)).re
  let g (z : ℂ) := (aeval z b * conj (aeval z p)).re
  let h₀ (z : ℂ) := |g z / f z|
  let t := 1 + ∑ z ∈ S.toFinset, h₀ z
  have hn' : ∀ z, 0 ≤ h₀ z := fun _ => abs_nonneg _
  refine ⟨t,add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun z _ => hn' z),?_⟩
  intro y z he
  have hm : z ∈ S.toFinset := by
    rw [Multiset.mem_toFinset,mem_aroots]
    exact ⟨nonzero_diff p hn hp,by rw [map_sub,he,sub_self]⟩
  have ht : h₀ z < t := by
    have hk := Finset.single_le_sum (f:=h₀) (fun w _ => hn' w) hm
    unfold t
    linarith
  have hh : -g z < t * f z := by
    apply (div_lt_iff₀ (show 0 < f z from h y)).mp
    rw [neg_div]
    exact (neg_le_abs _).trans_lt ht
  rw [map_add,map_mul,aeval_C,add_mul,mul_assoc,Complex.coe_algebraMap,Complex.add_re,
    Complex.re_ofReal_mul]
  change 0 < t*f z + g z
  linarith

private theorem strong_even {p r : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = n)
    (hs : IsHurwitz p) (hr : r.natDegree < n)
    (hx : ∀ y : ℝ, let z := Complex.I * y
                   0 < (aeval z r * conj (aeval z p)).re)
    (j : ℕ) (ho : Odd j) (hj : 3 ≤ j) (hl : j+1 ≤ n) :
    p.coeff (n-1) * r.coeff (n-(j+1)) < r.coeff (n-2) * p.coeff (n-j) := by
  have ha : 0 < p.coeff (n-1) := by
    have h := (good_hurwitz p hm hs).pos 1 (by omega)
    rwa [coeff_reverse,hd,revAt_le (by omega : 1 ≤ n)] at h
  let k := n-(j+1)
  let c := (p.coeff (n-2)*p.coeff (n-j)+1)/p.coeff (n-1) - p.coeff k
  have hc : p.coeff (n-1)*(p.coeff k + c) = p.coeff (n-2)*p.coeff (n-j)+1 := by
    unfold c
    rw [add_sub_cancel, mul_div_cancel₀ _ ha.ne']
  obtain ⟨t,ht,hv⟩ := enlarge (by omega : 0 < n) ha hx (C c * X^k)
  let v := C t * r + C c * X^k
  have hdv : v.natDegree < n := by
    apply lt_of_le_of_lt (natDegree_add_le _ _) (max_lt _ _)
    · exact (natDegree_C_mul_le _ _).trans_lt hr
    · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X_pow];unfold k;omega)
  obtain ⟨hm',hd',hs'⟩ := raise_hurwitz hm hd hs hdv hv
  have h := even_coeff_bound _ hm' hs' j ho (by omega)
  rw [Nat.odd_iff] at ho
  have h1 : Odd (n+(n-1)) := by rw [Nat.odd_iff];omega
  have h2 : Even (n+(n-2)) := by rw [Nat.even_iff];omega
  have hj' : Odd (n+(n-j)) := by rw [Nat.odd_iff];omega
  have hk : Even (n+k) := by rw [Nat.even_iff];unfold k;omega
  have hk' : n-2 ≠ k := by unfold k;omega
  rw [hd',raise,splice_odd _ _ _ _ h1,splice_even _ _ _ _ h2,
    splice_odd _ _ _ _ hj',splice_even _ _ _ _ hk] at h
  simp only [v,coeff_add,add_sub_cancel_right,coeff_C_mul] at h
  by_contra! hh
  have he : (X^k : ℝ[X]).coeff (n-2) = 0 := by simp [coeff_X_pow,hk']
  simp only [he,mul_zero,add_zero,coeff_X_pow_self,mul_one] at h
  linarith only [h,hc,mul_le_mul_of_nonneg_left hh ht.le]

private theorem dropped (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) :
    ((-A).charpoly - skipped A i).natDegree < n+1 := by
  apply Nat.lt_succ_of_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [skipped_eq,coeff_sub]
  rcases (show n+1 ≤ j by omega).eq_or_lt with rfl|hlt
  · have h := (-A).charpoly_monic.coeff_natDegree
    have h' := (-(A.updateRow i 0)).charpoly_monic.coeff_natDegree
    simp only [charpoly_natDegree_eq_dim,Fintype.card_fin] at h h'
    rw [h,h',sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by simpa using hlt),
    coeff_eq_zero_of_natDegree_lt (by simpa using hlt),sub_self]

theorem through_even_lt (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP2 A)
    (hs : Stable A) (i : Fin n) (j : ℕ) (ho : Odd j) (hj : 3 ≤ j) (hl : j+1 ≤ n) :
    A.trace * through A i (j+1) < through A i 2 * minors A j := by
  cases n with
  | zero => omega
  | succ n =>
    have ht := Matrix.trace_eq_neg_charpoly_coeff (-A)
    rw [Fintype.card_fin,trace_neg,neg_inj] at ht
    rw [ht,through_eq _ _ _ hl,through_eq _ _ _ (by omega),minors_eq _ _ (by omega)]
    apply strong_even (-A).charpoly_monic (by simp) ((stable_iff A).mp hs) (dropped A i) _ j ho hj hl
    intro y
    simpa only [map_sub,skipped,map_mul,aeval_X,eval_shift] using Row.inner h i y

theorem even_sum_lt (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP2 A)
    (hs : Stable A) (j : ℕ) (ho : Odd j) (hj : 3 ≤ j) (hl : j+1 ≤ n) :
    (↑(j+1 : ℕ) : ℝ) * A.trace * minors A (j+1) < 2 * minors A 2 * minors A j := by
  have : NeZero n := ⟨by omega⟩
  have t := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    through_even_lt A h hs i j ho hj hl
  rw [← Finset.mul_sum, ← Finset.sum_mul,through_sum,through_sum] at t
  push_cast at t ⊢
  linarith only [t]

end
end MF31.Conditional

#print axioms MF31.Conditional.through_even_lt
#print axioms MF31.Conditional.even_sum_lt
