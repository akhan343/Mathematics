module
public import FR11.Openness

/-! # Integral witnesses for every feasible budget -/
@[expose] public section
noncomputable section
open Matrix Filter Topology
namespace FR11.Integral

variable {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}

def IntegerEntries (A : Family 𝕜 d m) : Prop :=
  ∀ j i k, ∃ a b : ℤ, A j i k = (a : 𝕜) + (b : 𝕜) * RCLike.I

def cut (n : ℕ) (x : ℝ) : ℤ :=
  (⌊max x 0 * n⌋₊ : ℤ) - (⌊max (-x) 0 * n⌋₊ : ℤ)

theorem cut_neg (n : ℕ) (x : ℝ) : cut n (-x) = - cut n x := by
  simp [cut]

theorem cut_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => (cut n x : ℝ) / (n : ℝ)) atTop (𝓝 x) := by
  have h := ((tendsto_nat_floor_mul_div_atTop (le_max_right x 0)).sub
    (tendsto_nat_floor_mul_div_atTop (le_max_right (-x) 0))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hx : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with h'|h'
    · rw [max_eq_left h',max_eq_right (by linarith),sub_zero]
    · rw [max_eq_right h',max_eq_left (by linarith)]
      ring
  rw [hx] at h
  simpa only [cut,Int.cast_sub,Int.cast_natCast,sub_div,Function.comp_def] using h

def entry (n : ℕ) (z : 𝕜) : 𝕜 :=
  (cut n (RCLike.re z) : 𝕜) + (cut n (RCLike.im z) : 𝕜) * RCLike.I

theorem entry_star (n : ℕ) (z : 𝕜) : star (entry n z) = entry n (star z) := by
  simp [entry,RCLike.star_def,RCLike.conj_I,cut_neg]

theorem entry_tendsto (z : 𝕜) :
    Tendsto (fun n : ℕ => ((n : 𝕜)⁻¹ * entry n z)) atTop (𝓝 z) := by
  have hv (u : ℝ) : Tendsto (fun n : ℕ => (cut n u : 𝕜) / (n : 𝕜)) atTop (𝓝 (u : 𝕜)) := by
    simpa only [Function.comp_def,RCLike.ofReal_div,RCLike.ofReal_natCast,RCLike.ofReal_intCast]
      using (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp (cut_tendsto u)
  have h := (hv (RCLike.re z)).add ((hv (RCLike.im z)).mul_const RCLike.I)
  rw [RCLike.re_add_im] at h
  exact h.congr' (Eventually.of_forall fun n => by dsimp [entry]; ring)

def quantize (A : Family 𝕜 d m) (n : ℕ) : Family 𝕜 d m := fun j =>
  (A j).map (entry n)

theorem integral (A : Family 𝕜 d m) (n : ℕ) : IntegerEntries (quantize A n) :=
  fun _ _ _ => ⟨_,_,rfl⟩

theorem hermitian {A : Family 𝕜 d m} (hA : ∀ j, (A j).IsHermitian) (n : ℕ) :
    ∀ j, (quantize A n j).IsHermitian := by
  intro j
  apply IsHermitian.ext
  intro i k
  simp only [quantize,map_apply,entry_star,IsHermitian.ext_iff.mp (hA j) i k]

theorem converge (A : Family 𝕜 d m) :
    Tendsto (fun n : ℕ => ((n : 𝕜)⁻¹ • quantize A n)) atTop (𝓝 A) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro k
  exact entry_tendsto (A j i k)

theorem retrieves {A : Family 𝕜 d m} (hr : Retrieves A) :
    ∀ᶠ n : ℕ in atTop, Retrieves (quantize A n) := by
  filter_upwards [(converge A).eventually (isOpen_retrieves.eventually_mem hr)] with n hn
  change Retrieves ((n : 𝕜)⁻¹ • quantize A n) at hn
  intro x y h
  apply hn
  funext j
  have he := congrFun h j
  simp only [quad,Pi.smul_apply,smul_mulVec,dotProduct_smul,smul_eq_mul] at he ⊢
  rw [he]

theorem feasible_iff_integer :
    Feasible 𝕜 d m ↔ ∃ A : Family 𝕜 d m, IntegerEntries A ∧ (∀ j, (A j).IsHermitian) ∧
      Retrieves A := by
  constructor
  · rintro ⟨A,hA,hr⟩
    obtain ⟨n,hn⟩ := (retrieves hr).exists
    exact ⟨_,integral A n,hermitian hA n,hn⟩
  · rintro ⟨A,_,hA,hr⟩
    exact ⟨A,hA,hr⟩

#print axioms retrieves
#print axioms feasible_iff_integer

end FR11.Integral
