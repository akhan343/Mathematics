module
public import RA18.SphereFourth
@[expose] public section

/-! All rows lie on tetrahedral lines or on at most two midpoint axes. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def Vertex (a b c v : Vec) := v=a ∨ v=b ∨ v=c ∨ v=fourthRow a b c
def VertexLine (a b c v : Vec) := ∃ u, Vertex a b c u ∧ Line v u
def AxisLine (a b c v : Vec) (i : Idx) := proj a b c v i ^2=1/3

variable {ι : Type} {A : Frame ι 3} {a b c u v : Vec} {i j : Idx} {x y z : ℝ}

lemma VertexLine.neg (h : VertexLine a b c v) : VertexLine a b c (-v) := by
  obtain ⟨u,hu,rfl|rfl⟩ := h
  · exact ⟨_,hu,Or.inr rfl⟩
  · exact ⟨u,hu,Or.inl (neg_neg _)⟩

lemma AxisLine.neg (h : AxisLine a b c v i) : AxisLine a b c (-v) i := by
  simpa only [AxisLine,proj,dotProduct_neg,neg_sq] using h

lemma Regular.vertex_unit (h : Regular a b c) (hv : Vertex a b c v) : unitVec v := by
  rcases hv with rfl|rfl|rfl|rfl
  · exact h.aa
  · exact h.bb
  · exact h.cc
  · exact h.d.1

lemma Regular.vertex_pair (h : Regular a b c) (hu : Vertex a b c u) (hv : Vertex a b c v) :
    u ⬝ᵥ v=1 ∨ u ⬝ᵥ v= -1/3 := by
  have hda : fourthRow a b c ⬝ᵥ a= -1/3 := (dotProduct_comm _ _).trans h.d.2.1
  have hdb : fourthRow a b c ⬝ᵥ b= -1/3 := (dotProduct_comm _ _).trans h.d.2.2.1
  have hdc : fourthRow a b c ⬝ᵥ c= -1/3 := (dotProduct_comm _ _).trans h.d.2.2.2
  rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
    simp only [h.aa,h.bb,h.cc,h.ab,h.ac,h.ba,h.bc,h.ca,h.cb,h.d.1,h.d.2.1,h.d.2.2.1,h.d.2.2.2,
      hda,hdb,hdc,true_or,or_true]

lemma Regular.line_pair (h : Regular a b c) (hu : VertexLine a b c u) (hv : VertexLine a b c v) :
    (u ⬝ᵥ v)^2=1 ∨ (u ⬝ᵥ v)^2=1/9 := by
  obtain ⟨p,hp,hu'⟩ := hu
  obtain ⟨q,hq,hv'⟩ := hv
  have hh : (u ⬝ᵥ v)^2=(p ⬝ᵥ q)^2 := by
    rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl <;>
      simp only [dotProduct_neg,neg_dotProduct,neg_sq]
  rw [hh]
  rcases h.vertex_pair hp hq with he|he <;> rw [he] <;> norm_num

lemma Regular.vertex_proj (h : Regular a b c) (hv : VertexLine a b c v) (i : Idx) :
    proj a b c v i ^ 2=1/9 := by
  obtain ⟨u,hu,hu'⟩ := hv
  have he : proj a b c v i ^2=proj a b c u i ^2 := by
    rcases hu' with rfl|rfl <;> simp [proj,dotProduct_neg]
  rw [he]
  rcases hu with rfl|rfl|rfl|rfl <;> fin_cases i <;>
    norm_num [proj,Sphere.axes,mid,smul_dotProduct,add_dotProduct,h.aa,h.bb,h.cc,h.ab,h.ac,
      h.ba,h.bc,h.ca,h.cb,h.d.2.1,h.d.2.2.1,h.d.2.2.2]

lemma Regular.axis_equiv (h : Regular a b c) (hv : unitVec v) (i : Idx) :
    AxisLine a b c v i ↔ Line v (Real.sqrt 3 • Sphere.axes a b c i) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hu : unitVec (Real.sqrt 3 • Sphere.axes a b c i) := by
    simp only [unitVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,h.axes,ite_true]
    linarith only [hs]
  constructor
  · intro ha
    apply unit_line hu hv
    rw [smul_dotProduct,smul_eq_mul,mul_pow,hs]
    unfold AxisLine proj at ha
    linarith only [ha]
  rintro (rfl|rfl) <;>
    simp only [AxisLine,proj,dotProduct_smul,dotProduct_neg,neg_sq,smul_eq_mul,h.axes,ite_true,mul_pow,hs] <;>
    norm_num

lemma Regular.axis_zero (h : Regular a b c) (hv : unitVec v)
    (ha : AxisLine a b c v i) (hj : j ≠ i) : proj a b c v j = 0 := by
  rcases (h.axis_equiv hv i).mp ha with rfl|rfl <;>
    simp [proj,dotProduct_smul,dotProduct_neg,h.axes,hj]

lemma Regular.axis_dot (h : Regular a b c) (hu : unitVec u)
    (ha : AxisLine a b c u i) (v : Vec) :
    (u ⬝ᵥ v)^2=3*(proj a b c v i)^2 := by
  rcases (h.axis_equiv hu i).mp ha with rfl|rfl <;>
    simp [proj,smul_dotProduct,neg_dotProduct,mul_pow]

lemma Regular.axis_pair (h : Regular a b c) (hu : unitVec u) (hv : unitVec v)
    (ha : AxisLine a b c u i) (hb : AxisLine a b c v j) :
    (u ⬝ᵥ v)^2=if i=j then 1 else 0 := by
  rw [h.axis_dot hu ha]
  split
  · subst i
    unfold AxisLine at hb
    linarith only [hb]
  rw [h.axis_zero hv hb (by assumption)]
  norm_num

lemma flat_faces (h : Flat x y z) : (-x+y+z)^2=1 ∨ (x-y+z)^2=1 ∨
    (x+y-z)^2=1 ∨ (-x-y-z)^2=1 := by
  have hh (u : ℝ) (hu : u^2=1/9) : u=1/3 ∨ u= -(1/3) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [hu])
  rcases hh _ h.1 with rfl|rfl <;> rcases hh _ h.2.1 with rfl|rfl <;>
    rcases hh _ h.2.2 with rfl|rfl <;> norm_num

lemma Regular.flat_line (h : Regular a b c) (hv : unitVec v)
    (hh : Flat (proj a b c v 0) (proj a b c v 1) (proj a b c v 2)) :
    VertexLine a b c v := by
  obtain ⟨ha,hb,hc,hd⟩ := formula a b c v
  have hf := flat_faces hh
  rw [← ha,← hb,← hc,← hd] at hf
  rcases hf with hf|hf|hf|hf
  · exact ⟨a,Or.inl rfl,unit_line h.aa hv hf⟩
  · exact ⟨b,Or.inr (Or.inl rfl),unit_line h.bb hv hf⟩
  · exact ⟨c,Or.inr (Or.inr (Or.inl rfl)),unit_line h.cc hv hf⟩
  · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),unit_line h.d.1 hv hf⟩

lemma Both.choice (h : Both x y z) (hs : x^2+y^2+z^2=1/3) :
    Flat x y z ∨ x^2=1/3 ∨ y^2=1/3 ∨ z^2=1/3 := by
  have aux (u v : ℝ) (hh : |u*v| ≤ 0) : u=0 ∨ v=0 :=
    mul_eq_zero.mp (abs_eq_zero.mp ((abs_nonneg _).antisymm' hh))
  by_cases hx : x=0
  · have ht := h.1
    rw [hx] at ht hs
    rcases aux y z (by simpa using ht) with hy|hz
    · exact Or.inr (Or.inr (Or.inr (by rw [hy] at hs; linarith only [hs])))
    exact Or.inr (Or.inr (Or.inl (by rw [hz] at hs; linarith only [hs])))
  by_cases hy : y=0
  · have ht := h.2.1
    rw [hy] at ht hs
    have hz := (aux x z (by simpa using ht)).resolve_left hx
    exact Or.inr (Or.inl (by rw [hz] at hs; linarith only [hs]))
  by_cases hz : z=0
  · have ht := h.2.2
    rw [hz] at ht
    exact False.elim (hy ((aux x y (by simpa using ht)).resolve_left hx))
  exact Or.inl (h.flat hs hx hy hz)

theorem TetraIn.lines (h : TetraIn A a b c) (hu : UnitFamily A) (hm : WeakMiss A)
    (hv : Members A v) : VertexLine a b c v ∨ ∃ i, AxisLine a b c v i := by
  rcases (h.both hu hm hv).choice (h.sum (hv.unit hu)) with hh|hh|hh|hh
  · exact Or.inl (h.flat_line (hv.unit hu) hh)
  · exact Or.inr ⟨0,hh⟩
  · exact Or.inr ⟨1,hh⟩
  · exact Or.inr ⟨2,hh⟩

#print axioms Regular.axis_equiv
#print axioms TetraIn.lines
end RA18.Sphere
