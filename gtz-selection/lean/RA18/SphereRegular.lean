module
public import RA18.SphereStrict
@[expose] public section

/-! The tetrahedral coordinates at the equality endpoint. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

structure Regular (a b c : Vec) : Prop where
  aa : a ⬝ᵥ a=1
  bb : b ⬝ᵥ b=1
  cc : c ⬝ᵥ c=1
  ab : a ⬝ᵥ b= -1/3
  ac : a ⬝ᵥ c= -1/3
  bc : b ⬝ᵥ c= -1/3

def fourthRow (a b c : Vec) := -(a+b+c)
def axes (a b c : Vec) : Idx → Vec := ![mid b c,mid a c,mid a b]
def proj (a b c v : Vec) : Vec := fun i => axes a b c i ⬝ᵥ v

structure TriangleIn {ι : Type} (B : Frame ι 3) (a b c : Vec) : Prop extends Regular a b c where
  ma : Members B a
  mb : Members B b
  mc : Members B c

structure TetraIn {ι : Type} (B : Frame ι 3) (a b c : Vec) : Prop extends TriangleIn B a b c where
  md : Members B (fourthRow a b c)

variable {ι : Type} {B : Frame ι 3} {a b c v : Vec}

lemma orient_member (ha : Members B a) (c : Vec) :
    ∃ e, Members B e ∧ c ⬝ᵥ e= -|c ⬝ᵥ a| ∧ ∀ v, |e ⬝ᵥ v|=|a ⬝ᵥ v| := by
  obtain ⟨e,he,h⟩ := orient a c
  refine ⟨e,?_,h,?_⟩
  · rcases he with rfl|rfl
    · exact ha
    exact ha.neg
  · intro v
    rcases he with rfl|rfl
    · rfl
    rw [neg_dotProduct,abs_neg]

theorem orient_regular (hu : UnitFamily B) (hm : WeakMiss B) (ht : Tight B) :
    ∃ a b c, TriangleIn B a b c := by
  obtain ⟨a,b,c,ha,hb,hc,h1,h2,h3⟩ := ht
  obtain ⟨u,hu',heu,huv⟩ := orient_member hb a
  obtain ⟨v,hv',hev,hvv⟩ := orient_member hc a
  have h4 : |u ⬝ᵥ v| ≤ 1/3 := by
    rw [huv,dotProduct_comm,hvv,dotProduct_comm]
    exact h3
  have h5 : |a ⬝ᵥ u| ≤ 1/3 := by rwa [heu,abs_neg,abs_abs]
  have h6 : |a ⬝ᵥ v| ≤ 1/3 := by rwa [hev,abs_neg,abs_abs]
  obtain ⟨he,hf,_,hp⟩ := tight_iff h5 h6 h4 (hm _ _ _ ha hu' hv' (by linarith only [h5]))
  rw [heu,abs_neg,abs_abs] at he
  rw [hev,abs_neg,abs_abs] at hf
  rw [heu,hev,he,hf] at hp
  exact ⟨a,u,v,⟨ha.unit hu,hu'.unit hu,hv'.unit hu,
    by rw [heu,he]; ring,by rw [hev,hf]; ring,by linarith only [hp]⟩,ha,hu',hv'⟩

lemma Regular.ba (h : Regular a b c) : b ⬝ᵥ a= -1/3 := (dotProduct_comm _ _).trans h.ab
lemma Regular.ca (h : Regular a b c) : c ⬝ᵥ a= -1/3 := (dotProduct_comm _ _).trans h.ac
lemma Regular.cb (h : Regular a b c) : c ⬝ᵥ b= -1/3 := (dotProduct_comm _ _).trans h.bc

lemma Regular.d (h : Regular a b c) :
    fourthRow a b c ⬝ᵥ fourthRow a b c=1 ∧ a ⬝ᵥ fourthRow a b c= -1/3 ∧
    b ⬝ᵥ fourthRow a b c= -1/3 ∧ c ⬝ᵥ fourthRow a b c= -1/3 := by
  simp only [fourthRow,neg_dotProduct,dotProduct_neg,dotProduct_add,add_dotProduct,
    h.aa,h.ab,h.ac,h.ba,h.bb,h.bc,h.ca,h.cb,h.cc]
  norm_num

lemma Regular.dots (h : Regular a b c) (u v : Vec) :
    u ⬝ᵥ v = 3*(proj a b c u ⬝ᵥ proj a b c v) := by
  have hvol : 0 < Vol a b c := by
    rw [vol_gram h.aa h.bb h.cc,h.ab,h.bc,h.ac]
    norm_num
  obtain ⟨x,y,z,rfl⟩ := NearTetra.repr hvol v
  rw [dotProduct_comm u,lin_dot]
  conv_rhs => rw [dotProduct,Fin.sum_univ_three]
  simp [proj,axes,mid,Lin,smul_dotProduct,add_dotProduct,dotProduct_add,dotProduct_smul,h.aa,h.ab,h.ac,h.ba,h.bb,h.bc,h.ca,h.cb,h.cc]
  ring

lemma Regular.sum (h : Regular a b c) (hv : unitVec v) :
    proj a b c v 0 ^ 2 + proj a b c v 1 ^ 2 + proj a b c v 2 ^ 2 = 1/3 := by
  have hh := h.dots v v
  rw [show v ⬝ᵥ v=1 from hv,dotProduct,Fin.sum_univ_three] at hh
  linarith only [hh]

lemma Regular.axes (h : Regular a b c) (i j : Idx) :
    Sphere.axes a b c i ⬝ᵥ Sphere.axes a b c j = if i=j then 1/3 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [Sphere.axes,mid,smul_dotProduct,dotProduct_smul,
    add_dotProduct,dotProduct_add,h.aa,h.ab,h.ac,h.ba,h.bb,h.bc,h.ca,h.cb,h.cc]

lemma formula (a b c v : Vec) :
    a ⬝ᵥ v= -proj a b c v 0+proj a b c v 1+proj a b c v 2 ∧
    b ⬝ᵥ v= proj a b c v 0-proj a b c v 1+proj a b c v 2 ∧
    c ⬝ᵥ v= proj a b c v 0+proj a b c v 1-proj a b c v 2 ∧
    fourthRow a b c ⬝ᵥ v= -proj a b c v 0-proj a b c v 1-proj a b c v 2 := by
  simp [proj,axes,mid,fourthRow,smul_dotProduct,add_dotProduct,neg_dotProduct]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

#print axioms orient_regular
#print axioms Regular.dots
end RA18.Sphere
