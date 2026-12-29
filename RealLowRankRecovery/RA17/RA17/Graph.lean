import RA17.Sieve

/-! One finite incidence graph for each pair (d,r), independent of m. -/
namespace RA17.Graph
open Finset

def common (d r : ℕ) := (d^2+2) * ((∑ i ∈ range (d^2+1), scale d r i) + 1)
def order (d r : ℕ) := sizeAt d r (d^2) (common d r)

abbrev Vertex (d N : ℕ) := Entry d → Label N

variable {d r m N S : ℕ}

def cost (r : ℕ) (y : Vertex d N) : ℚ :=
  energy r (0 : Probe d 0 → ℚ) (node ∘ y)

def response (x y : Vertex d N) : ℚ :=
  (∑ j : Fin d, ∑ k : Fin d, node (x (j,k)) * node (y (j,k)))^2

def targets (d r S N : ℕ) := univ.filter (fun y : Vertex d N => cost r y ≤ (S:ℚ)⁻¹/2)

def edge (S : ℕ) (x y : Vertex d N) : Bool := decide ((S:ℚ)⁻¹/2 < response x y)

def integer (d r : ℕ) : ℤ :=
  let U := (univ : Finset (Vertex d (order d r)))
  Sieve.value U (targets d r (common d r) (order d r)) (edge (common d r)) (2^Sieve.bits U)

def width (d r : ℕ) := Sieve.bits (univ : Finset (Vertex d (order d r)))
def answer (d r : ℕ) := (integer d r).natAbs.factorization 2 / width d r

theorem common_pos (d r : ℕ) : 0 < common d r := by unfold common; positivity

theorem scale_bound (h : m ≤ d^2) :
    ((m:ℝ)+2) * (common d r : ℝ)⁻¹ ≤ (scale d r m : ℝ)⁻¹ := by
  have hs := single_le_sum (f := scale d r) (fun i _ => Nat.zero_le _)
    (show m ∈ range (d^2+1) from mem_range.mpr (Nat.lt_succ_of_le h))
  have hu : (m+2) * scale d r m ≤ common d r :=
    Nat.mul_le_mul (Nat.add_le_add_right h 2) (hs.trans (Nat.le_succ _))
  have hj := Nat.cast_pos (α := ℝ) |>.mpr (common_pos d r)
  have hk := Nat.cast_pos (α := ℝ) |>.mpr (scale_pos d r m)
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hj hk, one_mul]
  exact_mod_cast hu

theorem budget_all (h : m ≤ d^2) :
    Budget (degreeCap r) (massCap d r (d^2)) (residual d r m) :=
  (residual_budget ..).mono le_rfl (by unfold massCap; dsimp; gcongr)

theorem cost_nn (r : ℕ) (y : Vertex d N) : 0 ≤ cost r y := by
  unfold cost energy
  exact add_nonneg (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem split (r : ℕ) (x : Fin m → Vertex d N) (y : Vertex d N) :
    score (residual d r m) (point (Function.uncurry x)) (point y) =
      ((cost r y + ∑ i, response (x i) y : ℚ) : ℝ) := by
  rw [score_residual]
  have he : energy r (node ∘ Function.uncurry x) (node ∘ y) =
      cost r y + ∑ i, response (x i) y := by
    simp only [cost, energy, response, Function.comp_apply, Function.uncurry,
      Finset.sum_of_isEmpty,add_zero]
    rw [add_right_comm]
  rw [← he]
  exact (map_energy (Rat.castHom ℝ) r (node ∘ Function.uncurry x) (node ∘ y)).symm

def Hits (r S : ℕ) (x : Fin m → Vertex d N) :=
  ∀ y ∈ targets d r S N, ∃ i, edge S (x i) y = true

theorem enough {x : Fin m → Vertex d N} (h : Hits r S x) :
    Pass (residual d r m) S N (Function.uncurry x) := by
  intro y
  rw [split]
  have hs : (S:ℚ)⁻¹/2 < cost r y + ∑ i, response (x i) y := by
    have hn (i) (_ : i ∈ (univ : Finset (Fin m))) : 0 ≤ response (x i) y := sq_nonneg _
    by_cases hy : cost r y ≤ (S:ℚ)⁻¹/2
    · obtain ⟨i,hi⟩ := h y (mem_filter.mpr ⟨mem_univ _,hy⟩)
      rw [edge,decide_eq_true_eq] at hi
      exact (hi.trans_le (single_le_sum hn (mem_univ i))).trans_le
        (le_add_of_nonneg_left (cost_nn _ _))
    · exact (lt_of_not_ge hy).trans_le (le_add_of_nonneg_right (sum_nonneg hn))
  have hj := (Rat.cast_lt (K := ℝ)).mpr hs
  rw [Rat.cast_div,Rat.cast_inv,Rat.cast_natCast,Rat.cast_ofNat] at hj
  exact hj

theorem sound (hm : m ≤ d^2) {x : Fin m → Vertex d (order d r)}
    (h : Hits r (common d r) x) : Uniform r (unflatten (point (Function.uncurry x))) := by
  rw [uniform_energy]
  intro y hy
  rw [← score_residual]
  exact pass_sound (budget_all hm) (common_pos d r) (enough h) y hy

theorem misses {x : Fin m → Vertex d N} {y : Vertex d N}
    (hy : y ∈ targets d r S N) (h : ¬∃ i, edge S (x i) y = true) :
    score (residual d r m) (point (Function.uncurry x)) (point y) ≤
      (S:ℝ)⁻¹ / 2 + (m:ℝ) * ((S:ℝ)⁻¹ / 2) := by
  rw [split]
  have hu : ∑ i, response (x i) y ≤ (m:ℚ) * ((S:ℚ)⁻¹/2) := by
    have hh : ∀ i, response (x i) y ≤ (S:ℚ)⁻¹/2 := by
      simpa [edge,not_lt] using h
    simpa using (sum_le_sum (s := univ) fun i _ => hh i)
  have hj := (Rat.cast_le (K := ℝ)).mpr (add_le_add (mem_filter.mp hy).2 hu)
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_inv, Rat.cast_natCast,
    Rat.cast_ofNat] at hj ⊢
  exact hj

private theorem incompatible {s t u v z : ℝ} (ht : 0 < t) (hz : 0 ≤ z)
    (h1 : u - v < t / 2) (h2 : v ≤ t / 2 + z*(t / 2))
    (h3 : s < u) (h4 : (z+2)*t ≤ s) : False := by
  linarith [mul_nonneg hz ht.le]

private theorem rounded_hits (hs : 0 < S) (hp : Budget D H (residual d r m))
    (hscale : ((m:ℝ)+2) * (S : ℝ)⁻¹ ≤ (scale d r m : ℝ)⁻¹)
    (hw : Wins (residual d r m) (scale d r m : ℝ)⁻¹) :
    ∃ x : Fin m → Vertex d (mesh S D H), Hits r S x := by
  obtain ⟨u,hu,h⟩ := hw
  have hn := mesh_pos hs D H
  obtain ⟨x,hx⟩ := round_box hn hu
  refine ⟨Function.curry x, fun y hy => ?_⟩
  apply Classical.byContradiction
  intro hmiss
  have hl := misses hy hmiss
  rw [Function.uncurry_curry] at hl
  have hb := point_box hn y
  have he := score_delta hp hs hu (point_box hn x) hb hb hx
    (by intro i; rw [sub_self, abs_zero]; exact inv_nonneg.mpr (Nat.cast_nonneg _))
  exact incompatible (inv_pos.mpr (Nat.cast_pos.mpr hs)) (Nat.cast_nonneg m) he hl (h _ hb) hscale

theorem complete (hm : m ≤ d^2) (ha : Achievable d r m) :
    ∃ x : Fin m → Vertex d (order d r), Hits r (common d r) x := by
  have e : Probe d m ≃ Fin (m*(d*d)) := Fintype.equivFinOfCardEq (by simp [Probe,Entry])
  have f : Entry d ≃ Fin (d*d) := Fintype.equivFinOfCardEq (by simp [Entry])
  exact rounded_hits (common_pos d r) (budget_all hm) (scale_bound hm)
    (margin (residual_budget d r m) e f (achievable_wins.mp ha))

def coveringSets (d r : ℕ) :=
  Sieve.covers univ (targets d r (common d r) (order d r)) (edge (common d r))

theorem min_bound (C) (h : C ∈ coveringSets d r) : mu d r ≤ C.card := by
  by_cases hc : C.card ≤ d^2
  · let e : C ≃ Fin C.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
    let x : Fin C.card → Vertex d (order d r) := fun i => e.symm i
    have hh : Hits r (common d r) x := by
      intro y hy
      obtain ⟨a,ha,he⟩ := ((Sieve.covers_iff ..).mp h).2 y hy
      exact ⟨e ⟨a,ha⟩, by simp [x,he]⟩
    exact mu_le ⟨_,sound hc hh⟩
  · exact (mu_le_sq d r).trans (le_of_not_ge hc)

theorem min_attained (d r : ℕ) : ∃ C ∈ coveringSets d r, C.card = mu d r := by
  obtain ⟨x,hx⟩ := complete (mu_le_sq d r) (achievable_mu d r)
  let C := univ.image x
  have hc : C ∈ coveringSets d r := by
    refine (Sieve.covers_iff ..).mpr ⟨subset_univ _,fun y hy => ?_⟩
    obtain ⟨i,hi⟩ := hx y hy
    exact ⟨x i, mem_image_of_mem _ (mem_univ _), hi⟩
  exact ⟨C,hc,Nat.le_antisymm (by simpa using (card_image_le (f := x) (s := univ)))
    (min_bound _ hc)⟩

theorem answer_eq_mu (d r : ℕ) : answer d r = mu d r :=
  Sieve.extract _ _ _ min_bound (min_attained d r)

theorem integer_pos (d r : ℕ) : 0 < integer d r := by
  unfold integer
  rw [Sieve.expansion, Nat.cast_pos]
  obtain ⟨C,hc,_⟩ := min_attained d r
  exact sum_pos' (by intros; omega) ⟨C,hc,by positivity⟩

theorem two_adic_formula (d r : ℕ) :
    mu d r = multiplicity 2 (integer d r).natAbs / width d r := by
  rw [← answer_eq_mu,answer,Nat.factorization_def _ Nat.prime_two]

theorem strict_iff (d r : ℕ) :
    mu d r < d^2 - (d-2*r)^2 ↔
      ¬ (2^width d r)^(d^2-(d-2*r)^2) ∣ (integer d r).natAbs := by
  have hz := Int.natAbs_ne_zero.mpr (integer_pos d r).ne'
  have hw : 0 < width d r := Nat.succ_pos _
  rw [two_adic_formula, Nat.div_lt_iff_lt_mul hw, ← pow_mul,
    Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hz, not_le, Nat.mul_comm]

#print axioms sound
#print axioms complete
#print axioms min_bound
#print axioms min_attained
#print axioms integer_pos
#print axioms answer_eq_mu
#print axioms two_adic_formula
#print axioms strict_iff
end RA17.Graph
