module

public import FR11.GeneralMedian

/-!
# Sharp upper bounds on gain, including odd dimensions

A median-balanced kernel element gives loss at least 1/floor(d/2)
in real codimension at least two. A single kernel direction gives loss
at least 1/d. Only the exact difference cone is used.
-/

@[expose] public section
noncomputable section

open Matrix Complex

namespace FR11.Stability

open Pauli

variable {d n m : ℕ}

def Captures (f : Fin d → ℝ) (n : ℕ) : Prop :=
  ∃ g : Fin d → ℝ, (∀ U : unitaryGroup (Fin d) ℂ, rotate U g ∈ differenceCone ℂ d) ∧
    (∑ i, f i * g i) = (∑ i, g i * g i) ∧
    (∑ i, f i * f i) ≤ n * (∑ i, g i * g i)

theorem Captures.bound {A : Family ℂ d m} {X : Mat d} {c : ℝ} (hx : X.IsHermitian)
    (he : Captures hx.eigenvalues n) (hn : X ≠ 0) (hk : linearMeasurement A X = 0)
    (hc : Contractive A) (hs : Stable A c) :
    c ≤ 1 - 1 / (n : ℝ) := by
  obtain ⟨g,hg,hi,hf⟩ := he
  let H := rotate hx.eigenvectorUnitary g
  have hh := differenceCone_hermitian (hg hx.eigenvectorUnitary)
  have h1 : frob H = ∑ i, g i * g i := by
    rw [frob_trace hh, rotate_trace]
  have h2 : (trace (X*H)).re = frob H := by
    conv_lhs => rw [spectral X hx,rotate_trace]
    exact hi.trans h1.symm
  rw [← Median.frob_spectrum hx, ← h1] at hf
  have hp : 0 < frob X := lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _)
    (Ne.symm (mt frob_eq_zero.mp hn))
  have hpos : 0 < (n : ℝ) * frob H := hp.trans_le hf
  have hnp := pos_of_mul_pos_left hpos
    (show 0 ≤ frob H by rw [h1]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have h4 := hc (X - (n : ℝ) • H) (hx.sub (hh.smul (IsSelfAdjoint.all _)))
  rw [energy_sub hk, frob_sub hx hh, h2] at h4
  have h5 := mul_le_mul_of_nonneg_left (hs H (hg _)) (sq_nonneg (n : ℝ))
  apply (mul_le_mul_iff_left₀ (mul_pos hnp hpos)).mp
  field_simp
  nlinarith

theorem single_capture (f : Fin d → ℝ) (hd : 0 < d) : Captures f d := by
  have hu : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ (fun i => f i * f i) hu
  refine ⟨Pi.single i (f i),fun U => ?_,?_,?_⟩
  · have hd : diagonal (Complex.ofReal ∘ Pi.single i (f i)) =
        Matrix.single i i (f i : ℂ) + Matrix.single i i ((0 : ℝ) : ℂ) := by
      rw [← diagonal_single, ofReal_zero, Matrix.single_zero, add_zero]
      congr 1
      funext k
      simp [Pi.single_apply,apply_ite Complex.ofReal]
    obtain ⟨u,v,he⟩ := Three.two_entries (𝕜 := ℂ) i i (mul_zero (f i)).le
    rw [rotate, hd.trans he, Unitary.conjStarAlgAut_apply, mul_sub, sub_mul]
    refine ⟨U *ᵥ u, U *ᵥ v, ?_⟩
    simp only [lift, mul_vecMulVec, vecMulVec_mul, star_eq_conjTranspose, star_mulVec]
  · simp [Pi.single_apply,mul_ite,ite_mul]
  · have he : (∑ j, Pi.single i (f i) j * Pi.single i (f i) j) = f i * f i := by
      simp [Pi.single_apply,mul_ite,ite_mul]
    rw [he]
    simpa using Finset.sum_le_sum hi

namespace Median

theorem pos_part_bound {f : Fin d → ℝ} {a : ℝ}
    (hf : count f ≤ n) (ha : ∀ i, f i ≤ a) :
    (∑ i ∈ Finset.univ.filter (fun i => 0 < f i), f i * f i) ≤ n * a ^ 2 := by
  calc
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => 0 < f i), a ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [sq]
      exact mul_self_le_mul_self (Finset.mem_filter.mp hi).2.le (ha i)
    _ = count f * a ^ 2 := by simp [count]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (sq_nonneg _)

theorem two_sided_bound {f : Fin d → ℝ} {a b : ℝ}
    (hp : count f ≤ n) (hn : count (-f) ≤ n)
    (ha : ∀ i, f i ≤ a) (hb : ∀ i, b ≤ f i) :
    (∑ i, f i * f i) ≤ n * (a ^ 2 + b ^ 2) := by
  have he (i : Fin d) : f i * f i =
      (if 0 < f i then f i * f i else 0) + (if 0 < (-f) i then (-f) i * (-f) i else 0) := by
    simp only [Pi.neg_apply, neg_mul_neg]
    split <;> split <;> nlinarith
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => he i),
    Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, mul_add]
  apply add_le_add (pos_part_bound hp ha)
  simpa using pos_part_bound hn (a := -b) (fun i => neg_le_neg (hb i))

theorem balanced_capture {f : Fin d → ℝ} (hf : f ≠ 0)
    (hp : count f ≤ d/2) (hn : count (-f) ≤ d/2) : Captures f (d/2) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hf
  have hd := k.isLt
  have hu : (Finset.univ : Finset (Fin d)).Nonempty := ⟨k,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ f hu
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ f hu
  have ha (l : Fin d) : f l ≤ f i := hi l (Finset.mem_univ l)
  have hb (l : Fin d) : f j ≤ f l := hj l (Finset.mem_univ l)
  have ha0 : 0 ≤ f i := by
    by_contra! h
    have he : count (-f) = d := by
      have h0 (l : Fin d) : f l < 0 := (ha l).trans_lt h
      simp [count,h0]
    omega
  have hb0 : f j ≤ 0 := by
    by_contra! h
    have he : count f = d := by
      have h0 (l : Fin d) : 0 < f l := h.trans_le (hb l)
      simp [count,h0]
    omega
  have hne : i ≠ j := by
    intro he
    subst j
    apply hk
    change f k = 0
    linarith [ha k,hb k]
  refine ⟨pick f i j, fun U => pick_cone U f (mul_nonpos_of_nonneg_of_nonpos ha0 hb0),
    (pick_inner _ _ _).trans (pick_square f hne).symm, ?_⟩
  rw [pick_square f hne]
  exact two_sided_bound hp hn ha hb

end Median

theorem gain_bound_one {A : Family ℂ d m} (ha : ∀ j, (A j).IsHermitian)
    (hm : m < d*d) (hc : Contractive A) {c : ℝ} (hs : Stable A c) :
    c ≤ 1 - 1 / (d : ℝ) := by
  have hp : 0 < Module.finrank ℝ (Median.Null A) := by
    have := Median.nullity A
    omega
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
  let _ := Module.finrank_pos_iff.mp hp
  obtain ⟨x,hx⟩ := exists_ne (0 : Median.Null A)
  have hh : (Median.represent A x).IsHermitian := hermitize_hermitian _
  exact Captures.bound hh (single_capture _ hd) (Median.represent_ne hx)
    (Median.kernel ha x) hc hs

/-- Compared with the traceless-kernel bound, the denominator is rounded
down. The inequality is strictly stronger in every odd dimension. -/
theorem gain_bound_two {A : Family ℂ d m} (ha : ∀ j, (A j).IsHermitian)
    (hm : m + 1 < d*d) (hc : Contractive A) {c : ℝ} (hs : Stable A c) :
    c ≤ 1 - 1 / ((d/2 : ℕ) : ℝ) := by
  obtain ⟨x,hx,hp,hn⟩ := Median.balanced A hm
  have hh : (Median.represent A x).IsHermitian := hermitize_hermitian _
  have hne := Median.represent_ne hx
  have he := Median.balanced_capture (mt hh.eigenvalues_eq_zero_iff.mp hne)
    ((Median.inertia_pos hh).mp hp) ((Median.inertia_neg hh).mp hn)
  exact Captures.bound hh he hne (Median.kernel ha x) hc hs

end FR11.Stability
