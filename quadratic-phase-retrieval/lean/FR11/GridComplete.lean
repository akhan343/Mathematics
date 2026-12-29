module
public import FR11.Grid
public import FR11.GeneralCompact

/-! # Soundness, completeness and a certified Euclidean separation bound -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace FR11.Grid
open Certificate RealStability
variable {d m n : ℕ} {A : Tables d m}

theorem energy_bounds (x : Vec d) : ‖x‖^2 ≤ x ⬝ᵥ x ∧ x ⬝ᵥ x ≤ d * ‖x‖^2 := by
  simp only [dotProduct, ← sq]
  constructor
  · by_cases hx : x = 0
    · simp [hx]
    obtain ⟨i,hi⟩ := edge _ hx
    have he := single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rwa [← hi,sq_abs]
  · calc
      _ ≤ ∑ _ : Fin d, ‖x‖ ^ 2 := sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (coord x i) _
      _ = _ := by simp

theorem Passes.gain (h : Passes A n) (hn : 0 < n) :
    BilinearGain (toFamily A) (1 / ((d : ℝ)^2 * (n : ℝ)^4)) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hd : 0 < d := by
    obtain ⟨i,_⟩ := edge _ hx
    exact Nat.zero_lt_of_lt i.isLt
  obtain ⟨a,ha⟩ := h.margin hn hx hy
  have ht := pow_le_pow_left₀ (by positivity) ha 2
  rw [mul_pow,mul_pow,sq_abs,← pow_mul] at ht
  refine le_trans ?_ (single_le_sum (f := fun j => (x ⬝ᵥ (toFamily A j *ᵥ y))^2)
    (fun _ _ => sq_nonneg _) (mem_univ a))
  calc
    _ ≤ 1 / ((d : ℝ)^2 * (n : ℝ)^4) * (d * ‖x‖^2) * (d * ‖y‖^2) := by
      have := dot_pos hy
      gcongr <;> exact (energy_bounds _).2
    _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 / n^4 := by field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm _ ((n : ℝ)^4)]; exact ht)

theorem Passes.sound (h : Passes A n) (hn : 0 < n) : Nonsingular (toFamily A) := by
  intro x y hz
  by_contra! hk
  obtain ⟨a,ha⟩ := h.margin hn hk.1 hk.2
  rw [hz a,abs_zero,mul_zero] at ha
  exact (mul_pos (norm_pos_iff.mpr hk.1) (norm_pos_iff.mpr hk.2)).not_ge ha

theorem onCube_lower {u : Lattice d} (hu : onCube n u) :
    (n : ℝ)^2 ≤ embed u ⬝ᵥ embed u := by
  simpa only [norm_embed hu] using (energy_bounds (embed u)).1

theorem value_cast (u v : Lattice d) (a : Fin m) :
    (value A u v a : ℝ) = embed u ⬝ᵥ (toFamily A a *ᵥ embed v) := by
  simp only [value,embed,mulVec,dotProduct,toFamily,of_apply,mul_sum,Int.cast_sum,
    Int.cast_mul,mul_assoc]

def cutoff (A : Tables d m) : ℝ := ∑ a, (2 * (mass A a : ℝ)) ^ 2

theorem sufficient {g : ℝ} (hg : 0 < g) (h : BilinearGain (toFamily A) g)
    (hn : 0 < n) (hn' : cutoff A < g * (n : ℝ)^2) : Passes A n := by
  intro u v hu hv
  by_contra! hw
  have le (a : Fin m) : (embed u ⬝ᵥ (toFamily A a *ᵥ embed v)) ^ 2 ≤
      (2 * (mass A a : ℝ)) ^ 2 * (n : ℝ)^2 := by
    rw [← value_cast,← mul_pow,← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [mul_right_comm]
    exact_mod_cast hw a
  apply (mul_lt_mul_of_pos_right hn' (by positivity : 0 < (n : ℝ)^2)).not_ge
  calc
    _ ≤ g * (embed u ⬝ᵥ embed u) * (embed v ⬝ᵥ embed v) := by
      have hp := onCube_lower hu
      have hq := onCube_lower hv
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp hg.le) hq (by positivity)
        (mul_nonneg hg.le ((sq_nonneg _).trans hp))
    _ ≤ _ := h _ _
    _ ≤ _ := by rw [cutoff,sum_mul]; exact sum_le_sum fun a _ => le a

theorem complete (hd : 0 < d) (hs : Nonsingular (toFamily A)) :
    ∃ n : ℕ, 0 < n ∧ Passes A n := by
  obtain ⟨g,hg,h⟩ := positive_margin hd hs
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (cutoff A / g))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  have hn' : 0 < n := by exact_mod_cast (zero_lt_one.trans hn₁)
  refine ⟨n,hn',sufficient hg h hn' ?_⟩
  rw [div_lt_iff₀ hg,mul_comm] at hn₂
  exact hn₂.trans_le (mul_le_mul_of_nonneg_left (by nlinarith) hg.le)

theorem finite_grid (hd : 0 < d) (hA : ∀ j, (toFamily A j).IsHermitian) :
    Retrieves (toFamily A) ↔ ∃ n : ℕ, 0 < n ∧ Passes A n := by
  rw [retrieves_iff_nonsingular hA]
  exact ⟨complete hd,fun ⟨_,hn,h⟩ => h.sound hn⟩

theorem feasible (hd : 0 < d) :
    minimum ℝ d ≤ m ↔ ∃ A : Tables d m, (∀ a i j, A a i j = A a j i) ∧
      ∃ n : ℕ, 0 < n ∧ Passes A n := by
  rw [← feasible_iff,Integral.feasible_iff_integer]
  constructor
  · rintro ⟨B,hi,hb,hr⟩
    have ht (a i j) : ∃ b : ℤ, B a i j = b := by
      obtain ⟨b,c,he⟩ := hi a i j
      exact ⟨b,by simpa using he⟩
    choose A ha using ht
    have hB : B = toFamily A := by ext a i j; exact ha _ _ _
    subst B
    refine ⟨A,fun a i j => ?_,(finite_grid hd hb).mp hr⟩
    have he := IsHermitian.ext_iff.mp (hb a) j i
    simpa [toFamily] using he
  · rintro ⟨A,ha,h⟩
    have hh (a) : (toFamily A a).IsHermitian := by
      apply IsHermitian.ext
      intro i j
      simp only [toFamily,of_apply,star_trivial,ha a i j]
    exact ⟨_,fun a i j => ⟨A a i j,0,by simp [toFamily]⟩,hh,(finite_grid hd hh).mpr h⟩

#print axioms Passes.gain
#print axioms Passes.sound
#print axioms complete
#print axioms finite_grid
#print axioms feasible

end FR11.Grid
