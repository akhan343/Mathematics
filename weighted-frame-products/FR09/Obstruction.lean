module
public import FR09.Contraction
import Mathlib.Tactic

/-! A forbidden multiplier at a repeated prime divisor of a cyclic order. -/
@[expose] public section
noncomputable section
namespace FR09
variable {d p q : ℕ} [NeZero d]

private theorem orbit_constant (hd : d = p*q) (hp : p.Prime) (hdiv : p ∣ q)
    (f : ZMod d → ℂ) (hf : ∀ j, f ((1+q)*j) = f j) (j : ZMod d)
    (hj : ¬ p ∣ j.val) : f (j+q) = f j := by
  have hz : (p:ZMod d) * q = 0 := by rw [← Nat.cast_mul, ← hd,ZMod.natCast_self]
  have hq : (q:ZMod d) * q = 0 := by
    obtain ⟨u,hu⟩ := hdiv
    calc
      _ = ((p:ZMod d)*q)*u := by rw [hu,Nat.cast_mul]; ring
      _ = 0 := by rw [hz,zero_mul]
  have h (r : ℕ) : f (j + q * (j * r)) = f j := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← ih, ← hf (j+q*(j*r))]
      congr 1
      push_cast
      linear_combination -(j*r) * hq
  obtain ⟨r,_,hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.coprime_iff_not_dvd.mpr hj).symm hp.one_lt
  have he : j * (r:ZMod d) = 1 + p * ((j.val*r/p:ℕ) : ZMod d) := by
    have h₀ := Nat.mod_add_div (j.val*r) p
    rw [hr] at h₀
    have h₁ := congrArg (fun i : ℕ => (i:ZMod d)) h₀.symm
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_zmod_val] using h₁
  have ht := h r
  rw [he,mul_add,mul_one,← mul_assoc,mul_comm (q:ZMod d) p,hz,zero_mul,add_zero] at ht
  exact ht

private theorem bad_index (hd : d = p*q)
    (j : ZMod d) (hj : p ∣ j.val) : j ∈
      Finset.univ.image (fun i : Fin q => (p : ZMod d)*i.val) := by
  obtain ⟨i,hi⟩ := hj
  have h₀ := j.val_lt
  rw [hi,hd] at h₀
  have hl : i < q := lt_of_mul_lt_mul_left h₀ (Nat.zero_le _)
  exact Finset.mem_image.mpr ⟨⟨i,hl⟩,Finset.mem_univ _,by
    change (p:ZMod d) * i = j
    rw [← Nat.cast_mul, ← hi,ZMod.natCast_zmod_val]⟩

/-- For a prime p ≥ 3 with p² dividing d, simultaneous invariance under
1+d/p forces a nonzero autocorrelation. This excludes only that symmetry. -/
theorem forbidden_multiplier (hd : d = p*q) (hp : p.Prime) (h3 : 3 ≤ p)
    (hdiv : p ∣ q) {a b : ZMod d → ℂ} (hab : Admissible a b)
    (ha : ∀ j, a ((1+q)*j) = a j) (hb : ∀ j, b ((1+q)*j) = b j) :
    (q:ZMod d) ≠ 0 ∧ corr a b (q : ZMod d) ≠ 0 := by
  have hq : q ≠ 0 := by rintro rfl; simp [NeZero.ne d] at hd
  have hlt : 2*q < d := by
    rw [hd]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  constructor
  · intro he
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hh
    contradiction
  intro hf
  let S := Finset.univ.image (fun i : Fin q => (p:ZMod d) * i.val)
  have hs : S.card ≤ q := Finset.card_image_le.trans (by simp)
  let f (j : ZMod d) := a j * star (a (j+q)) + b j * star (b (j+q))
  have he : (∑ j, ((2:ℂ) - f j)) = (d:ℂ) * 2 := by
    change (∑ j, f j) = 0 at hf
    rw [Finset.sum_sub_distrib,hf]
    simp
  have hz (j : ZMod d) (_ : j ∈ Finset.univ) (hj : j ∉ S) : 2 - f j = 0 := by
    have hnd : ¬p ∣ j.val := fun h => hj (bad_index hd _ h)
    have hn : j ≠ 0 := by rintro rfl; simp at hnd
    unfold f
    rw [orbit_constant hd hp hdiv _ ha j hnd,orbit_constant hd hp hdiv _ hb j hnd]
    norm_num [Complex.star_def, Complex.mul_conj,Complex.normSq_eq_norm_sq,hab.unitA j hn,hab.unitB]
  rw [← Finset.sum_subset (Finset.subset_univ S) hz] at he
  have hh : ‖(d:ℂ)*2‖ ≤ (q:ℝ)*4 := by
    rw [← he]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ S, (4:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        apply (norm_sub_le _ _).trans
        rw [Complex.norm_two]
        unfold f
        apply (add_le_add le_rfl (norm_add_le _ _)).trans
        simp only [norm_mul,norm_star,hab.unitB,one_mul]
        have hA (t : ZMod d) : ‖a t‖ ≤ 1 := by
          by_cases h : t = 0
          · simp [h,hab.zero]
          exact (hab.unitA t h).le
        linarith [mul_le_mul (hA j) (hA (j+q)) (norm_nonneg _) zero_le_one]
      _ = (S.card:ℝ) * 4 := by simp
      _ ≤ _ := by gcongr
  rw [norm_mul,Complex.norm_natCast,Complex.norm_two] at hh
  have hh' : d*2 ≤ q*4 := by exact_mod_cast hh
  omega

end FR09
