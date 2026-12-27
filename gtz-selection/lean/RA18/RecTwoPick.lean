module
public import RA18.RecTwoSchedule
@[expose] public section

/-! A one-level choice rule without trigonometry. Orient three unit complex
phases so that their sum has maximum modulus. Its Fourier term then dominates
both other Fourier terms. -/
open Complex
open scoped ComplexConjugate
noncomputable section
namespace RA18.RecTwo
set_option maxHeartbeats 1600000

lemma components {u : ℂ} (hu : normSq u = 1) :
    u.re^2 + u.im^2 = 1 ∧ -1 ≤ u.im ∧ u.im ≤ 1 := by
  rw [normSq_apply] at hu
  constructor
  · linarith
  constructor <;> nlinarith [sq_nonneg u.re]

lemma circ_order {A B C : ℂ} (ha : normSq A = 1) (hb : normSq B = 1)
    (hc : normSq C = 1) (hp : A*B*C = 1) (h1 : C.re ≤ A.re) (h2 : C.re ≤ B.re)
    (hu : 0 ≤ A.re+C.re) (hv : 0 ≤ B.re+C.re) :
    (A.im+B.im+C.im)^2 ≤ 3 * (A.re+B.re+C.re)^2 := by
  obtain ⟨ae,al,au⟩ := components ha
  obtain ⟨be,bl,bu⟩ := components hb
  obtain ⟨ce,_,_⟩ := components hc
  have hA : 0 ≤ A.re := by linarith
  have hB : 0 ≤ B.re := by linarith
  have ab : A*B = conj C := by
    rw [← one_mul (conj C),← hp,mul_assoc (A*B),mul_conj,hc,ofReal_one,mul_one]
  have hc₁ := congrArg Complex.re ab
  have hc₂ := congrArg Complex.im ab
  rw [mul_re,conj_re] at hc₁
  rw [mul_im,conj_im] at hc₂
  have cl : -(1:ℝ)/2 ≤ C.re := by
    by_contra! ch
    have aa : 1/2 < A.re := by linarith
    have bb : 1/2 < B.re := by linarith
    nlinarith only [ae,be,hc₁,ch,mul_pos (sub_pos.mpr aa) (sub_pos.mpr bb),
      sq_nonneg (A.im-B.im),sq_nonneg (A.re-1/2),sq_nonneg (B.re-1/2),aa,bb]
  have tl : (1:ℝ)/2 ≤ A.re + B.re := by
    by_contra! th
    have hx : -(1:ℝ)/2 < C.im := by
      nlinarith only [hc₂,th,mul_nonneg hA (sub_nonneg.mpr bu),mul_nonneg hB (sub_nonneg.mpr au)]
    have hy : C.im < (1:ℝ)/2 := by
      nlinarith only [hc₂,th,mul_nonneg hA (sub_nonneg.mpr bl),mul_nonneg hB (sub_nonneg.mpr al)]
    have cz : C.re ≤ (1:ℝ)/2 := by linarith
    nlinarith only [ce,mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy),
      mul_nonneg (sub_nonneg.mpr cl) (sub_nonneg.mpr cz)]
  have a₁ : A+B = conj C * conj (A+B) := by
    rw [← ab,map_add,mul_add]
    rw [show A*B*conj A = B*(A*conj A) by ring,
        show A*B*conj B = A*(B*conj B) by ring,
        mul_conj,mul_conj,ha,hb,ofReal_one,mul_one,mul_one,add_comm]
  have a₂ := congrArg Complex.im a₁
  simp only [mul_im,conj_re,conj_im,add_re,add_im] at a₂
  have id : (1+C.re)*(A.im+B.im+C.im) = C.im*(1+C.re-(A.re+B.re)) := by
    linarith only [a₂]
  have ch : 0 < 1+C.re := by linarith
  have c₂ : C.im^2 ≤ 3*(1+C.re)^2 := by
    nlinarith only [ce,mul_nonneg ch.le (show 0 ≤ 1+2*C.re by linarith)]
  have vh : (1+C.re-(A.re+B.re))^2 ≤ (A.re+B.re+C.re)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1+2*C.re by linarith) (show 0 ≤ 2*(A.re+B.re)-1 by linarith)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ch)
  rw [← mul_pow,id,mul_pow]
  exact (mul_le_mul c₂ vh (sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))

lemma circ {A B C : ℂ} (ha : normSq A = 1) (hb : normSq B = 1)
    (hc : normSq C = 1) (hp : A*B*C = 1) (hu : 0 ≤ A.re+C.re) (hv : 0 ≤ B.re+C.re)
    (hw : 0 ≤ A.re+B.re) :
    (A.im+B.im+C.im)^2 ≤ 3 * (A.re+B.re+C.re)^2 := by
  rcases le_total C.re A.re with ca|ac
  · rcases le_total C.re B.re with cb|bc
    · exact circ_order ha hb hc hp ca cb hu hv
    · have h := circ_order ha hc hb (by rw [← hp]; ring) (bc.trans ca) bc hw (by linarith)
      linarith only [h]
  · rcases le_total A.re B.re with ab|ba
    · have h := circ_order hb hc ha (by rw [← hp]; ring) ab ac (by linarith) (by linarith)
      linarith only [h]
    · have h := circ_order ha hc hb (by rw [← hp]; ring) ba (ba.trans ac) hw (by linarith)
      linarith only [h]

lemma Cube.re_im {ω : ℂ} (hw : Cube ω) : ω.re = -1/2 ∧ (2*ω.im)^2 = 3 := by
  have hs := hw.rel
  rw [← hw.adj] at hs
  have er := congrArg Complex.re hs
  simp only [add_re,one_re,conj_re,zero_re] at er
  have hp : ω * conj ω = 1 := by rw [hw.adj,← pow_succ',hw.cubic]
  have hi := congrArg Complex.re hp
  simp only [mul_re,conj_re,conj_im,one_re] at hi
  have hr : ω.re = -1/2 := by linarith
  rw [hr] at hi
  exact ⟨hr,by linarith⟩

lemma sum_formula (d e f : ℂ) :
    normSq (d+e+f) = normSq d+normSq e+normSq f +
      2*((d*conj e).re+(e*conj f).re+(f*conj d).re) := by
  rw [normSq_add,normSq_add]
  simp only [mul_re,add_re,add_im,conj_re,conj_im]
  ring

lemma maximal {ω d e f : ℂ} (hw : Cube ω) (hd : normSq d=1)
    (he : normSq e=1) (hf : normSq f=1)
    (ha : normSq (-d+e+f) ≤ normSq (d+e+f))
    (hb : normSq (d+-e+f) ≤ normSq (d+e+f))
    (hc : normSq (d+e+-f) ≤ normSq (d+e+f)) :
    0 < normSq (f0 d e f) ∧
    max (normSq (f1 ω d e f)) (normSq (f2 ω d e f)) ≤ normSq (f0 d e f) := by
  simp only [sum_formula,normSq_neg,map_neg,neg_mul,mul_neg,neg_re] at ha hb hc
  let A := d*conj e
  let B := e*conj f
  let C := f*conj d
  have hu : 0 ≤ A.re+C.re := by unfold A C; linarith only [ha]
  have hv : 0 ≤ B.re+C.re := by unfold B C; linarith only [hc]
  have ht : 0 ≤ A.re+B.re := by unfold A B; linarith only [hb]
  have hp : A*B*C = 1 := by
    unfold A B C
    rw [show d*conj e*(e*conj f)*(f*conj d)=(d*conj d)*(e*conj e)*(f*conj f) by ring]
    simp [mul_conj,hd,he,hf]
  have chi := circ (A:=A) (B:=B) (C:=C)
    (by simp [A,normSq_mul,hd,he]) (by simp [B,normSq_mul,he,hf])
    (by simp [C,normSq_mul,hf,hd]) hp hu hv ht
  let X := A.re+B.re+C.re
  let Y := A.im+B.im+C.im
  have hxy : (2*ω.im*Y)^2 ≤ (3*X)^2 := by
    rw [mul_pow,hw.re_im.2]
    unfold X Y
    linarith only [chi]
  have hx : 0 ≤ X := by unfold X; linarith
  have up : 2*ω.im*Y ≤ 3*X := by
    by_contra! h
    nlinarith only [hxy,mul_pos (sub_pos.mpr h) (show 0 < 2*ω.im*Y+3*X by linarith)]
  have dn : -(3*X) ≤ 2*ω.im*Y := by
    by_contra! h
    nlinarith only [hxy,mul_pos (sub_pos.mpr h) (show 0 < 3*X-2*ω.im*Y by linarith)]
  have hn : normSq ω = 1 := by
    apply Complex.ofReal_injective
    rw [← mul_conj,hw.adj,← pow_succ',hw.cubic,ofReal_one]
  have e0 : normSq (f0 d e f) = (3+2*X)/9 := by
    rw [f0,normSq_div,sum_formula,hd,he,hf]
    unfold X A B C
    norm_num
  have e1 : normSq (f1 ω d e f) = (3-X+2*ω.im*Y)/9 := by
    rw [f1,normSq_div,sum_formula,normSq_mul,normSq_mul,map_pow,hn,hd,he,hf]
    rw [map_mul,map_mul,hw.adj2,hw.adj]
    rw [show d*(ω^2*conj e)=conj ω*A by unfold A; rw [hw.adj]; ring,
        show ω*e*(ω*conj f)=conj ω*B by unfold B; rw [hw.adj]; ring,
        show ω^2*f*conj d=conj ω*C by unfold C; rw [hw.adj]; ring]
    unfold X Y
    simp only [mul_re,conj_re,conj_im,hw.re_im.1]
    norm_num
    ring
  have e2 : normSq (f2 ω d e f) = (3-X-2*ω.im*Y)/9 := by
    rw [f2,normSq_div,sum_formula,normSq_mul,normSq_mul,map_pow,hn,hd,he,hf]
    rw [map_mul,map_mul,hw.adj2,hw.adj]
    rw [show d*(ω*conj e)=ω*A by unfold A; ring,
        show ω^2*e*(ω^2*conj f)=ω*B by
          unfold B
          rw [show ω^2*e*(ω^2*conj f)=ω^4*(e*conj f) by ring,hw.quartic],
        show ω*f*conj d=ω*C by unfold C; ring]
    unfold X Y
    simp only [mul_re,hw.re_im.1]
    norm_num
    ring
  rw [e0,e1,e2,max_le_iff]
  exact ⟨by linarith,by linarith,by linarith⟩


abbrev Tri := Fin 3 → ℂ
def UnitRow {ι : Type} (D : ι → ℂ) : Prop := ∀ i, normSq (D i) = 1
def Flip {ι : Type} (B D : ι → ℂ) : Prop := ∀ i, B i = D i ∨ B i = -D i

lemma Flip.unit {ι : Type} {B D : ι → ℂ} (h : Flip B D) (hD : UnitRow D) : UnitRow B := by
  intro i
  rcases h i with e|e <;> simp [e,hD i]

lemma Flip.neg {ι : Type} {B D : ι → ℂ} (h : Flip B D) : Flip (fun i => -B i) D := by
  intro i
  rcases h i with e|e <;> simp [e]

def x0 (D : Tri) := normSq (f0 (D 0) (D 1) (D 2))
def x1 (ω : ℂ) (D : Tri) := normSq (f1 ω (D 0) (D 1) (D 2))
def x2 (ω : ℂ) (D : Tri) := normSq (f2 ω (D 0) (D 1) (D 2))
def cost (ω : ℂ) (D : Tri) := 1+max (x1 ω D) (x2 ω D) / x0 D

theorem choose_three {ω : ℂ} (hw : Cube ω) (D : Tri) (hD : UnitRow D) :
    ∃ B : Tri, Flip B D ∧ 0 < x0 B ∧ cost ω B ≤ 2 := by
  classical
  let L := fun i => ({D i,-D i} : Finset ℂ)
  let s := (L 0 ×ˢ L 1) ×ˢ L 2
  obtain ⟨⟨⟨d,e⟩,f⟩,hm,hh⟩ := s.exists_max_image (fun t => normSq (t.1.1+t.1.2+t.2))
    ⟨((D 0,D 1),D 2),by simp [s,L]⟩
  simp only [s,Finset.mem_product] at hm
  have hmem : ∀ (i : Fin 3) (z : ℂ), z ∈ L i → -z ∈ L i := by
    intro i z hz
    simp [L] at hz
    rcases hz with rfl|rfl <;> simp [L]
  have hunit : ∀ (i : Fin 3) (z : ℂ), z ∈ L i → normSq z = 1 := by
    intro i z hz
    simp [L] at hz
    rcases hz with rfl|rfl <;> simp [hD i]
  have hd := hunit _ _ hm.1.1
  have he := hunit _ _ hm.1.2
  have hf := hunit _ _ hm.2
  obtain ⟨hp,hp'⟩ := maximal hw hd he hf
    (hh ((-d,e),f) (by simp only [s,Finset.mem_product]; exact ⟨⟨hmem _ _ hm.1.1,hm.1.2⟩,hm.2⟩))
    (hh ((d,-e),f) (by simp only [s,Finset.mem_product]; exact ⟨⟨hm.1.1,hmem _ _ hm.1.2⟩,hm.2⟩))
    (hh ((d,e),-f) (by simp only [s,Finset.mem_product]; exact ⟨hm.1,hmem _ _ hm.2⟩))
  refine ⟨![d,e,f],?_,hp,?_⟩
  · simp [L] at hm
    intro i
    fin_cases i
    · exact hm.1.1
    · exact hm.1.2
    · exact hm.2
  · unfold cost
    exact (add_le_add_right ((div_le_one hp).mpr hp') 1).trans (by norm_num)

#print axioms choose_three
end RA18.RecTwo
