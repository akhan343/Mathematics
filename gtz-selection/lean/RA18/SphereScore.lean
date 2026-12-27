module
public import RA18.SphereWalls
@[expose] public section

/-! Fourth-row score and mass-limited separating forms. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1200000
set_option linter.style.longLine false

def Fourth (x y z : ℝ) (v : Vec) : Prop :=
  quad (G x y z) v=1 ∧ First x y z v ∧
  1 + (quad (H x y z) 1 - 3)/(3*cap x y z) ≤ score v

variable {A : Rows} {w : Weights} {a b c v : Vec} {x y z : ℝ}
    {σ : Equiv.Perm Six} {p : Idx → Vec}

lemma Base.ones (h : Base A w a b c x y z) : 3 < quad (H x y z) 1 := by
  have hp := cs (testRow (tri a b c) 1) (realRow (tri a b c) 1)
  rw [h.dual,← h.metric,← h.primal] at hp
  have hg : form (G x y z) 1 1=3-2*(x+y+z) := by
    simp [form,G,mulVec,dotProduct,Fin.sum_univ_three]; ring
  have he : (1:Vec) ⬝ᵥ (1:Vec) = 3 := by norm_num [dotProduct,Fin.sum_univ_three]
  have h0 : 0 ≤ form (G x y z) 1 1 := by rw [h.primal]; exact self_nn _
  have h1 : form (G x y z) 1 1 < 3 := by
    linarith only [hg,h.dom.big,(abs_le.mp h.dom.third).1]
  rw [he] at hp
  unfold quad
  by_contra! hn
  linarith only [hp,h1,mul_le_mul_of_nonneg_right hn h0]

lemma Coords.d0 (h : Coords A w a b c x y z σ p) (i : Idx) :
    0 ≤ d₀ w σ i ∧ d₀ w σ i ≤ cap x y z := ⟨h.bad.iso.nn _,h.mass _⟩

lemma Coords.d1 (h : Coords A w a b c x y z σ p) (i : Idx) :
    0 ≤ d₁ w σ i ∧ d₁ w σ i ≤ cap x y z := ⟨h.bad.iso.nn _,h.mass _⟩

lemma Coords.nonzero (h : Coords A w a b c x y z σ p) (i : Idx) : p i ≠ 0 := by
  intro he
  have hu := h.normal i
  simp [he,quad,form] at hu

lemma Coords.score_bound (h : Coords A w a b c x y z σ p)
    (j : Idx) (hj : ∀ i, score (p i) ≤ score (p j)) :
    1 + (quad (H x y z) 1 - 3)/(3*cap x y z) ≤ score (p j) := by
  have hs := h.covariance 1 1
  have he : quad (H x y z) 1 =
      (∑ i, d₀ w σ i) + (∑ i, d₁ w σ i * score (p i)) := by
    simpa only [quad,score,Pi.one_apply,one_mul,mul_one,pow_two] using hs
  have ht := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hj i) (h.d1 i).1
  rw [← sum_mul] at ht
  have hf : 1 ≤ score (p j) := by
    by_contra! hn
    have h0 : 0 ≤ ∑ i, d₁ w σ i := sum_nonneg fun i _ => (h.d1 i).1
    linarith only [ht,he,h.total,h.ones,mul_le_of_le_one_right h0 hn.le]
  have hm : (∑ i, d₁ w σ i) ≤ 3*cap x y z := by
    simpa [Idx] using sum_le_sum (s:=univ) fun i _ => (h.d1 i).2
  rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith only [h.dom.caps.1])]
  linarith only [he,ht,h.total,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hf)]

theorem Coords.fourth (h : Coords A w a b c x y z σ p) :
    ∃ j, Fourth x y z (p j) ∧ ∀ i, Further x y z (p j) (p i) := by
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun i => score (p i)) univ_nonempty
  have hm (i) := hj i (mem_univ _)
  exact ⟨j,⟨h.normal j,h.first j,h.score_bound j hm⟩,fun i => h.further j i (hm i)⟩

lemma trace_H (L M : Mat) : (L*M).trace=∑ i, form M (L i) (e i) := by
  unfold Matrix.trace
  refine sum_congr rfl fun i _ => ?_
  rw [form,e,mulVec_single_one]
  rfl

theorem Coords.trace (h : Coords A w a b c x y z σ p) (L : Mat) :
    (L*H x y z).trace =
      (∑ i, d₀ w σ i * L i i) +
      (∑ i, d₁ w σ i * quad L (p i)) := by
  rw [trace_H]
  simp only [h.covariance,sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · simp [e]
    · intro j _ hj
      simp [e,hj]
    · simp
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    congr 1
    unfold quad form
    rw [dotProduct_comm]
    simp only [e,single_one_dotProduct]
    rfl

def extra (t β : ℝ) := max (t-β) 0

lemma clip {d b τ C : ℝ} (hd : 0 ≤ d) (hc : d ≤ C) (hs : b ≤ τ) (β : ℝ) :
    d*b ≤ d*β+C*extra τ β := by
  have hh : b-β ≤ extra τ β := le_trans (by linarith : b-β ≤ τ-β) (le_max_left _ _)
  linarith only [mul_le_mul_of_nonneg_left hh hd,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ extra τ β from le_max_right _ _)]

def tail (L : Mat) (v : Option Vec) (τ β : ℝ) :=
  match v with
  | none => 3 * extra τ β
  | some u => extra (quad L u) β + 2 * extra τ β

def maxTotal (L : Mat) (v : Option Vec) (C τ β : ℝ) :=
  3*β+C*((∑ i, extra (L i i) β)+tail L v τ β)

def Separated (x y z : ℝ) (v : Option Vec) (P : Vec → Prop) : Prop :=
  (∀ u : Vec, u ≠ 0 → P u → False) ∨
  ∃ (L : Mat) (τ β : ℝ),
    maxTotal L v (cap x y z) τ β < (L*H x y z).trace ∧
    ∀ u : Vec, u ≠ 0 → P u → quad L u < τ*quad (G x y z) u

lemma Coords.separate (h : Coords A w a b c x y z σ p) (P : Vec → Prop)
    (hp : ∀ i, P (p i)) (j : Option Idx)
    (hs : Separated x y z (j.map p) P) : False := by
  rcases hs with hs|⟨L,τ,β,hτ,hh⟩
  · exact hs (p 0) (h.nonzero 0) (hp 0)
  have hu (i : Idx) : quad L (p i) ≤ τ := by
    have hr := hh (p i) (h.nonzero i) (hp i)
    rw [h.normal,mul_one] at hr
    exact hr.le
  let t := fun i : Idx => if some i=j then quad L (p i) else τ
  have ht (i : Idx) : quad L (p i) ≤ t i := by
    unfold t
    split
    · exact le_rfl
    · exact hu i
  have h1 := sum_le_sum (s:=univ) fun i _ =>
    clip (h.d0 i).1 (h.d0 i).2 (le_refl (L i i)) β
  have h2 := sum_le_sum (s:=univ) fun i _ =>
    clip (h.d1 i).1 (h.d1 i).2 (ht i) β
  have h3 : (∑ i, extra (t i) β)=tail L (j.map p) τ β := by
    cases j with
    | none => simp [t,tail,Idx]
    | some j =>
      fin_cases j <;> simp [t,tail,Fin.sum_univ_three] <;> ring
  rw [sum_add_distrib,← sum_mul,← mul_sum] at h1 h2
  rw [h3] at h2
  rw [h.trace,maxTotal] at hτ
  linarith only [h1,h2,hτ,congrArg (fun u : ℝ => u*β) h.total]

#print axioms Coords.fourth
#print axioms Coords.separate
end RA18.Sphere
