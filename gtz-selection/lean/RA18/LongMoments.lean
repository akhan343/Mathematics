module
public import RA18.DerivativeLongDefs
public import RA18.LongScalar
@[expose] public section

open Polynomial Finset
noncomputable section
namespace RA18.Volume.Long

private def pack (m : Multiset ℝ) : ℝ[X] :=
  (m.map (fun z => 1-X*C z : ℝ → ℝ[X])).prod

private def mom (m : Multiset ℝ) (k : ℕ) := (m.map (fun z => z^k)).sum

private lemma pack_coeff (m : Multiset ℝ) :
    (pack m).coeff 0 = 1 ∧
    (pack m).coeff 1 = -mom m 1 ∧
    2*(pack m).coeff 2 = (mom m 1)^2 - mom m 2 ∧
    6*(pack m).coeff 3 = -(mom m 1)^3 + 3*mom m 1*mom m 2 - 2*mom m 3 := by
  induction m using Multiset.induction_on with
  | empty => simp only [pack,mom,Multiset.map_zero,Multiset.prod_zero,Multiset.sum_zero, Polynomial.coeff_one]; norm_num
  | cons a m ih =>
    obtain ⟨h0,h1,h2,h3⟩ := ih
    have e : pack (a ::ₘ m) = pack m - X * pack m * C a := by
      simp [pack]
      ring
    have h (k : ℕ) : mom (a ::ₘ m) k = a^k + mom m k := by simp [mom]
    rw [e]
    have g (n : ℕ) : (pack m - X * pack m * C a).coeff (n+1) =
        (pack m).coeff (n+1) - (pack m).coeff n*a := by
      rw [coeff_sub,coeff_mul_C,coeff_X_mul]
    refine ⟨?_,?_,?_,?_⟩
    · rw [coeff_sub,h0,coeff_zero_eq_eval_zero]
      simp
    · rw [g 0,h,h1,h0]
      ring
    · rw [g 1,h,h,h1]
      linarith only [h2]
    · rw [g 2,h,h,h]
      linarith only [h3,congrArg (fun x : ℝ => x*a) h2]

private lemma moments (m : Multiset ℝ) (hp : ∀ x ∈ m, 0 ≤ x) (t : ℝ) :
    0 ≤ mom m 1 ∧
    0 ≤ mom m 2 - 2*t*mom m 1 + m.card*t^2 ∧
    0 ≤ mom m 3 - 2*t*mom m 2 + t^2*mom m 1 := by
  induction m using Multiset.induction_on with
  | empty => simp [mom]
  | cons a m ih =>
    have h (k : ℕ) : mom (a ::ₘ m) k = a^k + mom m k := by simp [mom]
    have ha := hp a (Multiset.mem_cons_self _ _)
    obtain ⟨h1,h2,h3⟩ := ih (fun x hx => hp x (Multiset.mem_cons_of_mem hx))
    simp only [h,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith,by linarith only [h2,sq_nonneg (a-t)],
      by linarith only [h3,mul_nonneg ha (sq_nonneg (a-t))]⟩

private def scaled (r : ℕ) (M : ℕ → ℝ) (t : ℝ) : ℝ[X] :=
  ∑ j ∈ range (r+1), C ((-t)^(r-j)*M j)*X^(r-j)

private lemma scaled_coeff (r : ℕ) (M : ℕ → ℝ) (t : ℝ) (k : ℕ) (hk : k ≤ r) :
    (scaled r M t).coeff k = (-t)^k*M (r-k) := by
  rw [scaled,finsetSum_coeff,sum_eq_single (r-k),coeff_C_mul_X_pow, Nat.sub_sub_self hk,
    ite_eq_left rfl]
  · intro j hj hne
    have hj' := mem_range.mp hj
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro h
    simp at h

private lemma scaled_eval (r : ℕ) (M : ℕ → ℝ) (t z : ℝ) :
    (scaled r M t).eval z = (coeffPoly r M).eval (t*z) := by
  simp only [scaled,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,coeff_eval]
  refine sum_congr rfl fun i _ => ?_
  rw [← neg_mul,mul_pow]
  ring


private lemma pack_eval (m : Multiset ℝ) (x : ℝ) :
    (pack m).eval x = (m.map fun y => 1 - x*y).prod := by
  simp only [pack,eval_multiset_prod,Multiset.map_map,Function.comp_def,eval_sub,eval_one,eval_mul,eval_X,eval_C]

private lemma scaled_factor (r : ℕ) (M : ℕ → ℝ) (a t : ℝ)
    (ha : 0 < a) (ht : t = (r:ℝ)*a/3)
    (hf : (coeffPoly r M).Splits) (hz : (coeffPoly r M).eval a = 0)
    (hp : ∀ x : ℝ, x ≤ 0 → 0 < (coeffPoly r M).eval x) :
    ∃ m : Multiset ℝ, m.card + 1 ≤ r ∧ (∀ x ∈ m, 0 ≤ x) ∧
      scaled r M t = C (M r) * pack ((r:ℝ)/3 ::ₘ m) := by
  have hn : coeffPoly r M ≠ 0 := by
    intro h
    have hh := hp 0 le_rfl
    simp [h] at hh
  have hd : (coeffPoly r M).natDegree ≤ r := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_mul_le.trans
    simp
  obtain ⟨q,hq⟩ := (dvd_iff_isRoot (a := a) (p := coeffPoly r M)).mpr hz
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq; contradiction
  have hfq : q.Splits := hf.of_dvd hn ⟨X - C a,hq.trans (mul_comm _ _)⟩
  have hqd : q.roots.card + 1 ≤ r := by
    rw [hq,natDegree_mul (X_sub_C_ne_zero a) hq0,natDegree_X_sub_C] at hd
    have := card_roots' q
    omega
  have hqp (u : ℝ) (hu : u ∈ q.roots) : 0 < u := by
    by_contra! h
    have h0 := hp u h
    rw [hq,eval_mul,show q.eval u = 0 from isRoot_of_mem_roots hu,mul_zero] at h0
    exact lt_irrefl _ h0
  let m := q.roots.map (fun u => t/u)
  refine ⟨m,by simpa only [m,Multiset.card_map],?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hx
    rw [ht]
    exact div_nonneg (by positivity) (hqp u hu).le
  have hprod (y : ℝ) : q.eval (t*y) = q.eval 0 * (pack m).eval y := by
    rw [pack_eval,hfq.eval_eq_prod_roots,hfq.eval_eq_prod_roots,mul_assoc]
    congr 1
    unfold m
    rw [Multiset.map_map, ← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro u hu
    have hu0 := (hqp u hu).ne'
    simp only [Function.comp_apply]
    field_simp
    ring
  have h0 : M r = -a*q.eval 0 := by
    have h := scaled_coeff r M t 0 (Nat.zero_le _)
    rw [coeff_zero_eq_eval_zero,scaled_eval,mul_zero,hq,eval_mul] at h
    simpa using h.symm
  apply Polynomial.funext
  intro y
  rw [scaled_eval,hq,eval_mul,eval_sub,eval_X,eval_C,hprod,eval_mul,eval_C,h0,
     pack_eval,pack_eval,Multiset.map_cons,Multiset.prod_cons,ht]
  ring


private lemma moment_form (r S B C D K : ℝ) (hr : 0 < r) :
    r*E1 r S = 3*(r/3+(r-1)*S) ∧
    (B = (r-1)*S^2 + r*(r-1)*(r-2)*D →
      r*(r-1)*E2 r S D = 3*((r/3+(r-1)*S)^2 - ((r/3)^2 + B))) ∧
    (B = (r-1)*S^2 + r*(r-1)*(r-2)*D →
      C = 2*S*B - (r-1)*S^3 + r*(r-1)*(r-2)*K →
      r*(r-1)*(r-2)*E3 r S D K =
        (r/3+(r-1)*S)^3 - 3*(r/3+(r-1)*S)*((r/3)^2+B) + 2*((r/3)^3+C)) := by
  refine ⟨?_,fun hB => ?_,fun hB hC => ?_⟩
  · unfold E1
    field_simp
  · rw [hB]
    unfold E2
    field_simp
    ring
  · rw [hC,hB]
    unfold E3
    field_simp
    ring

set_option maxHeartbeats 900000 in
theorem obtain_moments (r : ℕ) (hr : 8 ≤ r) (M : ℕ → ℝ) (a t : ℝ)
    (ha : 0 < a) (ht : t = (r:ℝ)*a/3)
    (hf : (coeffPoly r M).Splits) (hz : (coeffPoly r M).eval a = 0)
    (hp : ∀ x : ℝ, x ≤ 0 → 0 < (coeffPoly r M).eval x) :
    ∃ S D K : ℝ, 0 ≤ S ∧ 0 ≤ D ∧ 0 ≤ K ∧
      3*t*M (r-1) = M r * (r*E1 r S) ∧
      6*t^2*M (r-2) = M r * ((r:ℝ)*(r-1)*E2 r S D) ∧
      6*t^3*M (r-3) = M r * ((r:ℝ)*(r-1)*(r-2)*E3 r S D K) := by
  obtain ⟨m,hcard,hm,hpck⟩ := scaled_factor r M a t ha ht hf hz hp
  have hr' : 8 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hr1 : 0 < (r:ℝ)-1 := by linarith
  have hr2 : 0 < (r:ℝ)-2 := by linarith
  let p := (r:ℝ)*(r-1)*(r-2)
  have hP : 0 < p := by unfold p; positivity
  let S := mom m 1 / ((r:ℝ)-1)
  let D := (mom m 2 - ((r:ℝ)-1)*S^2) / p
  let K := (mom m 3 - 2*S*mom m 2 + ((r:ℝ)-1)*S^3) / p
  have e₁ : mom m 1 = ((r:ℝ)-1)*S := by unfold S; field_simp
  have e₂ : mom m 2 = ((r:ℝ)-1)*S^2 + (r:ℝ)*(r-1)*(r-2)*D := by
    change _ = _ + p*D
    unfold D
    field_simp
    ring
  have e₃ : mom m 3 = 2*S*mom m 2 - ((r:ℝ)-1)*S^3 + (r:ℝ)*(r-1)*(r-2)*K := by
    change _ = _ + p*K
    unfold K
    field_simp
    ring
  obtain ⟨h1,h2,h3⟩ := moments m hm S
  have hcard' : (m.card:ℝ)+1 ≤ (r:ℝ) := by exact_mod_cast hcard
  rw [e₁] at h2 h3
  have hS : 0 ≤ S := div_nonneg h1 hr1.le
  have hD : 0 ≤ D := div_nonneg
    (by linarith only [h2,mul_le_mul_of_nonneg_right hcard' (sq_nonneg S)]) hP.le
  have hK : 0 ≤ K := div_nonneg (by linarith only [h3]) hP.le
  refine ⟨S,D,K,hS,hD,hK,?_⟩
  obtain ⟨f1,f2,f3⟩ := moment_form r S (mom m 2) (mom m 3) D K hr0
  obtain ⟨_,g1,g2,g3⟩ := pack_coeff ((r:ℝ)/3 ::ₘ m)
  have e (k : ℕ) : mom ((r:ℝ)/3 ::ₘ m) k = ((r:ℝ)/3)^k + mom m k := by simp [mom]
  simp only [e,pow_one,e₁] at g1 g2 g3
  have h (k : ℕ) (hk : k ≤ r) :
      (-t)^k*M (r-k) = M r * (pack ((r:ℝ)/3 ::ₘ m)).coeff k := by
    rw [← scaled_coeff _ _ _ _ hk,hpck,coeff_C_mul]
  rw [f1,f2 e₂,f3 e₂ e₃]
  refine ⟨?_,?_,?_⟩
  · linarith only [h 1 (by omega),congrArg (fun x : ℝ => M r*x) g1]
  · linarith only [h 2 (by omega),congrArg (fun x : ℝ => M r*x) g2]
  · linarith only [h 3 (by omega),congrArg (fun x : ℝ => M r*x) g3]

end RA18.Volume.Long
