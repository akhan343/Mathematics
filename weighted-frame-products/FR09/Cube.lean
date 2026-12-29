module
public import FR09.Signal

/-!
# A cubic lift with constant normalized Fourier phase

Use the four disjoint tensor supports of the ternary Turyn construction.
Negating and conjugating the last factor of the three-signal term preserves
the normalized phase g in the transform, while its pointwise square is
unchanged. No extension field is needed for this step.
-/
@[expose] public section
noncomputable section

namespace FR09.QS
namespace Cube

variable {G : Type}

def triple (a b c : G → ℂ) (x : G × G × G) := a x.1 * b x.2.1 * c x.2.2

def kernel (D : G → G → ℂ) (k : G × G × G) := triple (D k.1) (D k.2.1) (D k.2.2)

theorem fourth_mul {x y : ℂ} (hx : fourth x) (hy : fourth y) : fourth (x*y) := by
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> simp [fourth]

theorem fourth_neg_star {x : ℂ} (hx : fourth x) : fourth (-star x) := by
  rcases hx with rfl|rfl|rfl|rfl <;> simp [fourth]

theorem fourth_star {x : ℂ} (hx : fourth x) : fourth (star x) := by
  rcases hx with rfl|rfl|rfl|rfl <;> simp [fourth]

theorem star_sq {x : ℂ} (hx : x = 0 ∨ fourth x) : (star x)^2 = x^2 := by
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp

section Support
variable [AddCommGroup G] [DecidableEq G]

def time (a b : G → ℂ) :=
  triple a a b + triple a (impulse G) 1 + triple (impulse G) 1 a + triple 1 a (impulse G)

def freq (a b : G → ℂ) :=
  triple a a b + triple a 1 (impulse G) + triple 1 (impulse G) a + triple (impulse G) a 1

variable {a b : G → ℂ}

theorem time_fourth (az : a 0 = 0) (bz : b 0 = 0)
    (ha : ∀ j, j ≠ 0 → fourth (a j)) (hb : ∀ j, j ≠ 0 → fourth (b j))
    (x : G × G × G) (hx : x ≠ 0) : fourth (time a b x) := by
  rcases x with ⟨x,y,z⟩
  by_cases h₁ : x = 0 <;> by_cases h₂ : y = 0 <;> by_cases h₃ : z = 0 <;>
    simp [time,triple,impulse,h₁,h₂,h₃,az,bz] at hx ⊢
  all_goals first | exact ha _ (by assumption) | exact fourth_mul (fourth_mul (ha _ h₁) (ha _ h₂)) (hb _ h₃)

theorem freq_fourth (az : a 0 = 0) (bz : b 0 = 0)
    (ha : ∀ j, j ≠ 0 → fourth (a j)) (hb : ∀ j, j ≠ 0 → fourth (b j))
    (x : G × G × G) (hx : x ≠ 0) : fourth (freq a b x) := by
  rcases x with ⟨x,y,z⟩
  by_cases h₁ : x = 0 <;> by_cases h₂ : y = 0 <;> by_cases h₃ : z = 0 <;>
    simp [freq,triple,impulse,h₁,h₂,h₃,az,bz] at hx ⊢
  all_goals first | exact ha _ (by assumption) | exact fourth_mul (fourth_mul (ha _ h₁) (ha _ h₂)) (hb _ h₃)

theorem time_sq (az : a 0 = 0) (bz : b 0 = 0) :
    (fun j => time a b j ^ 2) = time (fun j => a j ^ 2) (fun j => b j ^ 2) := by
  funext ⟨x,y,z⟩
  by_cases h₁ : x = 0 <;> by_cases h₂ : y = 0 <;> by_cases h₃ : z = 0 <;>
    simp [time,triple,impulse,h₁,h₂,h₃,az,bz,mul_pow]

theorem freq_sq (az : a 0 = 0) (bz : b 0 = 0) :
    (fun j => freq a b j ^ 2) = freq (fun j => a j ^ 2) (fun j => b j ^ 2) := by
  funext ⟨x,y,z⟩
  by_cases h₁ : x = 0 <;> by_cases h₂ : y = 0 <;> by_cases h₃ : z = 0 <;>
    simp [freq,triple,impulse,h₁,h₂,h₃,az,bz,mul_pow]

theorem time_star (a b : G → ℂ) :
    (fun j => star (time a b j)) = time (fun j => star (a j)) (fun j => star (b j)) := by
  funext j
  simp [time,triple,star_mul',impulse,apply_ite (starRingEnd ℂ)]

theorem freq_star (a b : G → ℂ) :
    (fun j => star (freq a b j)) = freq (fun j => star (a j)) (fun j => star (b j)) := by
  funext j
  simp [freq,triple,star_mul',impulse,apply_ite (starRingEnd ℂ)]

theorem time_odd (ha : ∀ j, a (-j) = -a j) (hb : ∀ j, b (-j) = -b j)
    (x : G × G × G) : time a b (-x) = -time a b x := by
  have he (j : G) : impulse G (-j) = impulse G j := by simp [impulse]
  simp [time,triple,he,ha,hb]
  ring
end Support

section Fourier
variable [Fintype G]

theorem prod_sum (a b c : G → ℂ) :
    (∑ x : G × G × G, a x.1 * b x.2.1 * c x.2.2) =
    (∑ j, a j) * (∑ j, b j) * (∑ j, c j) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

theorem ft_triple (D : G → G → ℂ) (a b c : G → ℂ) (k : G × G × G) :
    ft (kernel D) (triple a b c) k = ft D a k.1 * ft D b k.2.1 * ft D c k.2.2 := by
  unfold ft kernel triple
  rw [← prod_sum (fun j => a j * D k.1 j) (fun j => b j * D k.2.1 j)
    (fun j => c j * D k.2.2 j)]
  apply Finset.sum_congr rfl
  intros
  ring

theorem ft_sum (D : G → G → ℂ) (a b : G → ℂ) (k : G) :
    ft D (a+b) k = ft D a k + ft D b k := by
  simp [ft, add_mul, Finset.sum_add_distrib]

variable [AddCommGroup G] [DecidableEq G]

theorem ft_impulse {D : G → G → ℂ} (h : ∀ k, D k 0 = 1) (k : G) :
    ft D (impulse G) k = 1 := by
  simp [ft,impulse,ite_mul,h]

theorem ft_time {D : G → G → ℂ} {a b c d : G → ℂ} {g : ℂ} {r : ℝ}
    (h0 : ∀ k, D k 0 = 1) (hr : ∀ k, ∑ j, D k j = (r : ℂ)^2 * impulse G k)
    (hu : ‖g‖ = 1)
    (ha : ∀ k, ft D a k = (r : ℂ) * g * c k)
    (hb : ∀ k, ft D b k = (r : ℂ) * star g * d k) (k : G × G × G) :
    ft (kernel D) (time a b) k = (r : ℂ)^3 * g * freq c d k := by
  have he : g * star g = 1 := by simp [Complex.mul_conj', hu]
  have h1 (i : G) : ft D 1 i = (r : ℂ)^2 * impulse G i := by simpa [ft] using hr i
  simp only [time, ft_sum, ft_triple, ha, hb, ft_impulse h0, h1]
  simp only [freq, Pi.add_apply, triple, Pi.one_apply]
  linear_combination (r : ℂ)^3 * g * c k.1 * c k.2.1 * d k.2.2 * he

end Fourier

variable [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem impulse_triple (x : G × G × G) :
    impulse (G × G × G) x = impulse G x.1 * impulse G x.2.1 * impulse G x.2.2 := by
  rcases x with ⟨x,y,z⟩
  simp [impulse]
  split_ifs <;> simp_all

theorem lift {D : G → G → ℂ} {f h : G → ℂ} {g : ℂ} {r : ℝ} (m : Model D f h g r) :
    Model (kernel D) (time f (fun j => -star (f j))) (freq h (fun j => star (h j))) g (r^3) := by
  have fz : -star (f 0) = 0 := by rw [m.fz, star_zero, neg_zero]
  have hz : star (h 0) = 0 := by rw [m.hz, star_zero]
  refine ⟨pow_pos m.pos _, ?_, m.unit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul, mul_comm 3 2, pow_mul, m.size]
    simp [Fintype.card_prod]
    ring
  · intro k
    simp [kernel,triple,m.zero]
  · intro k x y
    simp only [kernel,triple,Prod.fst_add,Prod.snd_add,m.add]
    ring
  · intro k
    unfold kernel triple
    rw [prod_sum, m.row, m.row, m.row, impulse_triple, Complex.ofReal_pow]
    ring
  · intro j
    unfold kernel triple
    rw [prod_sum (fun a => D a j.1) (fun b => D b j.2.1) (fun c => D c j.2.2),
      m.col, m.col, m.col, impulse_triple, Complex.ofReal_pow]
    ring
  · simp [time,triple,m.fz]
  · simp [freq,triple,m.hz]
  · exact time_fourth m.fz fz m.ff (fun j hj => fourth_neg_star (m.ff j hj))
  · exact freq_fourth m.hz hz m.hf (fun j hj => fourth_star (m.hf j hj))
  · exact time_odd m.odd (by intro j; simp [m.odd])
  · intro k
    rw [Complex.ofReal_pow]
    refine ft_time m.zero m.row m.unit m.spec ?_ k
    intro i
    have e := m.specStar i
    simp only [ft, neg_mul, Finset.sum_neg_distrib] at e ⊢
    rw [e, neg_neg]
  · intro k
    have e (x : G × G × G) : star (freq h (fun j => star (h j)) x) =
        freq (fun j => star (h j)) h x := by
      simpa using congrFun (freq_star h (fun j => star (h j))) x
    rw [time_star, e, Complex.ofReal_pow]
    simp only [star_neg, star_star]
    rw [neg_mul, ← mul_neg ((r : ℂ) ^ 3) (star g)]
    refine ft_time m.zero m.row (by simp [m.unit]) ?_ ?_ k
    · intro i
      rw [m.specStar]
      ring
    · intro i
      have he := m.spec i
      simp only [ft, neg_mul, Finset.sum_neg_distrib, star_neg, star_star] at he ⊢
      rw [he]
      ring
  · intro k
    have ef (i : G) : (-star (f i))^2 = f i^2 := by
      rw [neg_sq]
      exact star_sq (by by_cases e : i = 0; exact .inl (e ▸ m.fz); exact .inr (m.ff i e))
    have eh (i : G) : (star (h i))^2 = h i^2 :=
      star_sq (by by_cases e : i = 0; exact .inl (e ▸ m.hz); exact .inr (m.hf i e))
    have es := congrFun (freq_sq (a := h) (b := fun j => star (h j)) m.hz hz) k
    rw [time_sq m.fz (b := fun j => -star (f j)) fz, es, Complex.ofReal_pow]
    simp only [ef,eh]
    have hf (i : G) : ft D (fun j => f j ^ 2) i = (r : ℂ) * 1 * h i ^ 2 := by
      rw [mul_one,m.specSq]
    simpa using ft_time (a := fun j => f j ^ 2) (b := fun j => f j ^ 2)
      (c := fun j => h j ^ 2) (d := fun j => h j ^ 2) (g := 1)
      m.zero m.row (by simp) hf (by simpa using hf) k

end Cube

/-- The additive group may be cubed without changing the phase parameter. -/
theorem Available.cube {n : ℕ} {g : ℂ} (h : Available n g) : Available (n^3) g := by
  obtain ⟨G,ag,fg,de,D,a,b,r,hc,hm⟩ := h
  refine ⟨G × G × G, inferInstance, inferInstance, inferInstance, _, _, _, _, ?_, Cube.lift hm⟩
  rw [Fintype.card_prod, Fintype.card_prod, hc]
  ring

/-- Arbitrarily many ternary lifts may reuse the same Fourier phase. -/
theorem Available.iterate_cube {n : ℕ} {g : ℂ} (h : Available n g) (k : ℕ) :
    Available (n ^ (3^k)) g := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact ih.cube

end FR09.QS
