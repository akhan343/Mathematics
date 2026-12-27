module
public import RA18.SphereLines
@[expose] public section

/-! Axis exclusion and exact line masses. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

open Classical in
def lineMass {ι : Type} [Fintype ι] (A : Frame ι 3) (w : ι → ℝ) (u : Vec) : ℝ :=
  ∑ i, if Line (A i) u then w i else 0

def Allowed (a b c : Vec) (m : Idx) (v : Vec) :=
  VertexLine a b c v ∨ ∃ i, i ≠ m ∧ AxisLine a b c v i

def Configuration {ι : Type} [Fintype ι] (A : Frame ι 3) (w : ι → ℝ) : Prop :=
  ∃ a b c, Regular a b c ∧
    (∀ u, Vertex a b c u → lineMass A w u=3/4) ∧
    (∀ i, 0 < w i → VertexLine a b c (A i)) ∧
    ∃ m, ∀ i, Allowed a b c m (A i)

variable {ι : Type} {A : Frame ι 3} {a b c u v : Vec} {i j m : Idx}

lemma Regular.orthogonal_axes (h : Regular a b c) (ha : unitVec u) (hb : unitVec v)
    (hu : AxisLine a b c u i) (hv : AxisLine a b c v j) (hj : i ≠ j) : |u ⬝ᵥ v|=0 := by
  have he := h.axis_pair ha hb hu hv
  rw [ite_eq_right hj] at he
  exact by rw [sq_eq_zero_iff.mp he,abs_zero]

theorem Regular.missing_axis (h : Regular a b c) (hu : UnitFamily A) (hm : WeakMiss A) :
    ∃ m, ∀ i, ¬AxisLine a b c (A i) m := by
  by_contra! hn
  obtain ⟨i,hi⟩ := hn 0
  obtain ⟨j,hj⟩ := hn 1
  obtain ⟨k,hk⟩ := hn 2
  have h1 := h.orthogonal_axes (hu i) (hu j) hi hj (by decide)
  have h2 := h.orthogonal_axes (hu i) (hu k) hi hk (by decide)
  have h3 := h.orthogonal_axes (hu j) (hu k) hj hk (by decide)
  exact hm.forbid (member A i) (member A j) (member A k)
    (by rw [h1]; norm_num) (by rw [h2]; norm_num) (by rw [h3]; norm_num)

theorem TetraIn.allowed (h : TetraIn A a b c) (hu : UnitFamily A) (hm : WeakMiss A) :
    ∃ m, ∀ i, Allowed a b c m (A i) := by
  obtain ⟨m,h0⟩ := h.missing_axis hu hm
  refine ⟨m,fun i => ?_⟩
  rcases h.lines hu hm (member A i) with ht|⟨j,hj⟩
  · exact Or.inl ht
  exact Or.inr ⟨j,fun e => h0 i (e ▸ hj),hj⟩

variable [Fintype ι] {w : ι → ℝ}

lemma Regular.support (h : Regular a b c) (hu : UnitFamily A) (hi : Isotropy A w)
    (hall : ∀ i, Allowed a b c m (A i)) : ∀ i, 0 < w i → VertexLine a b c (A i) := by
  have hb (i : ι) : (Sphere.axes a b c m ⬝ᵥ A i)^2 ≤ 1/9 := by
    rcases hall i with hv|⟨j,hj,hv⟩
    · exact (h.vertex_proj hv m).le
    change proj a b c (A i) m ^2 ≤ _
    rw [h.axis_zero (hu i) hv (Ne.symm hj)]
    norm_num
  intro i hp
  have hh : proj a b c (A i) m ^2=1/9 :=
    saturation hi _ _ (by rw [h.axes,ite_eq_left rfl]; norm_num) hb i hp
  rcases hall i with hv|⟨j,hj,hv⟩
  · exact hv
  rw [h.axis_zero (hu i) hv (Ne.symm hj)] at hh
  norm_num at hh

lemma Regular.masses (h : Regular a b c) (hu : UnitFamily A) (hi : Isotropy A w)
    (hs : ∀ i, 0 < w i → VertexLine a b c (A i)) (hv : Vertex a b c v) :
    lineMass A w v=3/4 := by
  classical
  have he (i : ι) : 9*(w i*((v ⬝ᵥ A i)*(v ⬝ᵥ A i))) =
      w i+8*(if Line (A i) v then w i else 0) := by
    rcases (hi.nn i).eq_or_lt with hw|hw
    · rw [← hw]; simp
    split
    · rename_i hl
      have hh : (v ⬝ᵥ A i)^2=1 := by
        have ht : v ⬝ᵥ v=1 := h.vertex_unit hv
        rcases hl with e|e
        · rw [e,ht,one_pow]
        rw [e,dotProduct_neg,ht]; norm_num
      rw [← pow_two,hh]
      ring
    · rename_i hl
      rcases h.line_pair ⟨v,hv,Or.inl rfl⟩ (hs i hw) with hh|hh
      · exact False.elim (hl (unit_line (h.vertex_unit hv) (hu i) hh))
      rw [← pow_two,hh]
      ring
  have hh := sum_congr (s₁:=univ) rfl (fun i _ => he i)
  rw [← mul_sum,hi.dot,sum_add_distrib,hi.total,← mul_sum,show v ⬝ᵥ v=1 from h.vertex_unit hv] at hh
  unfold lineMass
  linarith only [hh]

theorem configuration_of_no_strict (h : WeakStatement) (hu : UnitFamily A)
    (hi : Isotropy A w) (hn : ¬StrictWinner A) : Configuration A w := by
  have hm := (no_strict hu).mp hn
  obtain ⟨a,b,c,hf⟩ := four_lines h hu hi hm
  obtain ⟨m,hall⟩ := hf.allowed hu hm
  have hs := hf.support hu hi hall
  exact ⟨a,b,c,hf.toRegular,fun _ hv => hf.masses hu hi hs hv,hs,m,hall⟩

#print axioms Regular.support
#print axioms Regular.masses
#print axioms configuration_of_no_strict
end RA18.Sphere
