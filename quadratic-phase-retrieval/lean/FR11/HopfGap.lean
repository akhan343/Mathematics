module
public import FR11.HopfDigits

/-! # Polynomial relations descend to sufficiently long truncations -/

@[expose] public section
noncomputable section
namespace FR11.Hopf.Digits
open Filter Topology MvPolynomial

variable {N : ℕ}

def approx (b : Fin N → ℤ) (m : ℕ) (i : Fin N) := trunc m i + b i

def point (b : Fin N → ℤ) (i : Fin N) := value i + b i

theorem approx_abs (b : Fin N → ℤ) (m : ℕ) (i : Fin N) : |approx b m i| ≤ 1 + |(b i : ℝ)| :=
  (abs_add_le _ _).trans (add_le_add_left (trunc_abs i m) _)

theorem approx_close (b : Fin N → ℤ) (m : ℕ) (i : Fin N) :
    |approx b m i - point b i| * (den (m+1) : ℝ) ≤ 2 := by
  simpa only [approx,point,add_sub_add_right_eq_sub] using trunc_close i m

theorem approx_integral (b : Fin N → ℤ) (m : ℕ) (i : Fin N) :
    ∃ z : ℤ, (den m : ℝ) * approx b m i = z := by
  obtain ⟨z,hz⟩ := trunc_integral i m
  exact ⟨z+(den m : ℤ)*b i,by simp only [approx,mul_add,hz,Int.cast_add,Int.cast_mul,Int.cast_natCast]⟩

theorem approx_tendsto (b : Fin N → ℤ) : Tendsto (approx b) atTop (𝓝 (point b)) :=
  tendsto_pi_nhds.mpr fun i => (trunc_tendsto i).add tendsto_const_nhds

theorem polynomial_integral (b : Fin N → ℤ) (p : MvPolynomial (Fin N) ℚ) :
    ∃ c d : ℕ, 0 < c ∧ ∀ m, ∃ z : ℤ,
      (c : ℝ) * (den m : ℝ)^d * aeval (approx b m) p = z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den,0,a.den_pos,fun m => ⟨a.num,?_⟩⟩
    rw [aeval_C,pow_zero,mul_one]
    change (a.den : ℝ) * (a : ℝ) = _
    rw [Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast a.den_pos.ne')]
  | add p q hp hq =>
    obtain ⟨c,d,hc,hp⟩ := hp
    obtain ⟨e,f,he,hq⟩ := hq
    refine ⟨c*e,d+f,Nat.mul_pos hc he,?_⟩
    intro m
    obtain ⟨u,hu⟩ := hp m
    obtain ⟨v,hv⟩ := hq m
    refine ⟨(e : ℤ)*(den m : ℤ)^f*u + (c : ℤ)*(den m : ℤ)^d*v,?_⟩
    rw [map_add,pow_add]
    push_cast
    rw [← hu,← hv]
    ring
  | mul_X p i hp =>
    obtain ⟨c,d,hc,hp⟩ := hp
    refine ⟨c,d+1,hc,?_⟩
    intro m
    obtain ⟨u,hu⟩ := hp m
    obtain ⟨v,hv⟩ := approx_integral b m i
    refine ⟨u*v,?_⟩
    rw [map_mul,aeval_X,pow_succ,Int.cast_mul,←hu,←hv]
    ring

private theorem error_mul (a b x y t c d : ℝ) (ht : 0 ≤ t)
    (h : |a-b| *t ≤ c) (hx : |x| ≤ d) (he : |x-y| *t ≤ 2) :
    |a*x-b*y| *t ≤ c*d + |b| *2 := by
  rw [show a*x-b*y = (a-b)*x + b*(x-y) from by ring]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) ht).trans
  rw [abs_mul,abs_mul,add_mul,mul_right_comm,mul_assoc |b|]
  exact add_le_add (mul_le_mul h hx (abs_nonneg _) ((by positivity : 0 ≤ |a-b| *t).trans h))
    (mul_le_mul_of_nonneg_left he (abs_nonneg _))

theorem polynomial_close (b : Fin N → ℤ) (p : MvPolynomial (Fin N) ℚ) :
    ∃ C : ℝ, ∀ m, |aeval (approx b m) p - aeval (point b) p| * (den (m+1) : ℝ) ≤ C := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨c,hc⟩ := hp
    obtain ⟨d,hd⟩ := hq
    refine ⟨c+d,?_⟩
    intro m
    rw [map_add,map_add,add_sub_add_comm]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (den_pos _).le).trans
    rw [add_mul]
    exact add_le_add (hc m) (hd m)
  | mul_X p i hp =>
    obtain ⟨c,hc⟩ := hp
    refine ⟨c*(1+|(b i : ℝ)|)+|aeval (point b) p| *2,?_⟩
    intro m
    rw [map_mul,map_mul,aeval_X,aeval_X]
    exact error_mul _ _ _ _ _ _ _ (den_pos _).le (hc m) (approx_abs b m i) (approx_close b m i)

private theorem separation (c d : ℕ) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, (c : ℝ) * (den m : ℝ)^d * C < den (m+1) := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((c : ℝ)*C)
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop q] with m hm hm'
  have hh : (c : ℝ)*C < (den m : ℝ) := hq.trans_le
    ((Nat.cast_le.mpr hm').trans ((le_add_of_nonneg_right (by norm_num)).trans (den_ge_real m)))
  have hd := den_pos m
  calc
    _ = (den m : ℝ)^d * ((c : ℝ)*C) := by ring
    _ < (den m : ℝ)^d * den m := mul_lt_mul_of_pos_left hh (by positivity)
    _ = (den m : ℝ)^(d+1) := (pow_succ _ _).symm
    _ ≤ (den m : ℝ)^(m+2) :=
      pow_le_pow_right₀ (by linarith [den_ge_real m,show 0 ≤ (m : ℝ) from by positivity]) (by omega)
    _ = _ := by rw [den,Nat.cast_pow]

theorem relation (b : Fin N → ℤ) (p : MvPolynomial (Fin N) ℚ)
    (h : aeval (point b) p = 0) : ∀ᶠ m in atTop, aeval (approx b m) p = 0 := by
  obtain ⟨c,d,hc,hint⟩ := polynomial_integral b p
  obtain ⟨C,hC⟩ := polynomial_close b p
  filter_upwards [separation c d C] with m hm
  obtain ⟨z,hz⟩ := hint m
  have hD : 0 < (c : ℝ) * (den m : ℝ)^d := mul_pos (by positivity) (pow_pos (den_pos m) _)
  have hu := hC m
  rw [h,sub_zero] at hu
  have hlt : |(z : ℝ)| < 1 := by
    apply (mul_lt_mul_iff_left₀ (den_pos (m+1))).mp
    rw [one_mul,←hz,abs_mul,abs_of_pos hD,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu hD.le).trans_lt hm
  have hzero : z = 0 := by
    by_contra hn
    exact hlt.not_ge (by exact_mod_cast Int.one_le_abs hn)
  rw [hzero,Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hD.ne'

end FR11.Hopf.Digits
