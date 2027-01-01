module

public import MF31.CountPath
public import MF31.OddCoeff

/-! A homotopy proof of a Routh reduction with positive pivot. -/

@[expose] public section
namespace MF31.Conditional
open Polynomial FOWTCert Deletion
noncomputable section

private theorem count_factor {q : ℝ[X]} (hq : q.Monic) {a : ℝ} (ha : 0 < a) :
    countRight ((X + C a) * q) = countRight q := by
  unfold countRight
  rw [Polynomial.map_mul,Polynomial.roots_mul (mul_ne_zero
    ((monic_X_add_C a).map (algebraMap ℝ ℂ)).ne_zero (hq.map _).ne_zero)]
  simp
  simp [ha]

private theorem disjoint {u v : ℂ} {a y t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (h : (v.re = 0 ∧ u.im = 0) ∨ (v.im = 0 ∧ u.re = 0))
    (hp : (Complex.I*y+a)*v + a*u ≠ 0) :
    ((1:ℂ) - t) * ((Complex.I*y+a)*v + a*u) +
      t * ((Complex.I*y+a) * (v+u)) ≠ 0 := by
  intro hz
  have he : (a:ℂ)*v + Complex.I*y*t*u + (a*u+Complex.I*y*v) = 0 := by
    linear_combination hz
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  have hf : (a:ℂ)*v + Complex.I*y*t*u = 0 := by
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> apply Complex.ext <;>
      simp [h1,h2] at hr hi ⊢ <;> assumption
  rw [hf, zero_add] at he
  have hk : (a^2+t*y^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hu : u = 0 := by
    apply (mul_eq_zero.mp (show ((↑(a^2+t*y^2:ℝ)):ℂ)*u = 0 from ?_)).resolve_left
      (Complex.ofReal_ne_zero.mpr hk)
    push_cast
    linear_combination a*he - Complex.I*y*hf + y^2*t*u*Complex.I_sq
  rw [hu,mul_zero,add_zero] at hf
  have hv := (mul_eq_zero.mp hf).resolve_left (Complex.ofReal_ne_zero.mpr ha.ne')
  exact hp (by simp [hu,hv])

theorem routh_step {p q : ℝ[X]} (hp : p.Monic) (hq : q.Monic)
    (hd : p.natDegree = q.natDegree + 1) {a : ℝ} (ha : 0 < a)
    (he : ∀ y : ℝ, ∃ v u : ℂ,
      aeval (Complex.I*y) p = (Complex.I*y+a)*v + a*u ∧
      aeval (Complex.I*y) q = v+u ∧
      ((v.re = 0 ∧ u.im = 0) ∨ (v.im = 0 ∧ u.re = 0)))
    (hy : ∀ y : ℝ, aeval (Complex.I*y) p ≠ 0) :
    countRight p = countRight q ∧ ∀ y : ℝ, aeval (Complex.I*y) q ≠ 0 := by
  have hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, ((1:ℂ) - t) * aeval (Complex.I*y) p +
      t * aeval (Complex.I*y) ((X+C a) * q) ≠ 0 := by
    intro t ht y
    obtain ⟨v,u,hp',hq',hv⟩ := he y
    rw [map_mul,map_add,aeval_X,aeval_C,hp',hq']
    exact disjoint ha ht.1 hv (hp' ▸ hy y)
  refine ⟨(count_segment hp ((monic_X_add_C _).mul hq) hd ?_ hz).trans
    (count_factor hq ha), ?_⟩
  · rw [natDegree_mul (monic_X_add_C a).ne_zero hq.ne_zero, natDegree_X_add_C, add_comm]
  intro y hh
  exact hz 1 (by simp) y (by simp [hh])

theorem all_right {p : ℝ[X]} (hp : p.Monic)
    (hc : countRight p = p.natDegree)
    (hy : ∀ y : ℝ, aeval (Complex.I*y) p ≠ 0) :
    ∀ z : ℂ, aeval z p = 0 → 0 < z.re := by
  let Q := p.map (algebraMap ℝ ℂ)
  have he : Q.roots.filter (fun z => 0 ≤ z.re) = Q.roots := by
    apply Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
    rw [← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
    change Q.natDegree ≤ countRight p
    simp [Q,hc]
  intro z hz
  have hm : z ∈ Q.roots := by
    rw [mem_roots (hp.map _).ne_zero,IsRoot,eval_map_algebraMap,hz]
  rw [← he,Multiset.mem_filter] at hm
  rcases hm.2.eq_or_lt with hr|hr
  · exact False.elim (hy z.im (by rw [show Complex.I*z.im = z by
      apply Complex.ext <;> simp [← hr],hz]))
  exact hr

end
end MF31.Conditional

#print axioms MF31.Conditional.routh_step
#print axioms MF31.Conditional.all_right
