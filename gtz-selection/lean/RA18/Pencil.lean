module
public import RA18.Merge
public import RA18.Spectral
@[expose] public section
/-! Substitution of a real matrix pencil into the contraction lemma. -/
open Complex Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace RA18.Volume

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

abbrev Vec (r : ℕ) := Fin r → ℂ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

def row (A : Frame ι r) (i : ι) : Vec r := fun j => A i j
def rankOne (A : Frame ι r) (i : ι) := vecMulVec (row A i) (row A i)
def pencil (A : Frame ι r) (w : ℂ) (x : ι → ℂ) : Mat r :=
  w • 1 + ∑ i, x i • rankOne A i

lemma self_complex (v : Vec r) : star v ⬝ᵥ v = ((∑ j, normSq (v j) : ℝ):ℂ) := by
  simp only [dotProduct, Pi.star_apply,Complex.star_def,ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,Complex.mul_conj]

omit [Fintype ι] [DecidableEq ι] in
lemma rank_eval (A : Frame ι r) (i : ι) (v : Vec r) :
    star v ⬝ᵥ ((rankOne A i) *ᵥ v) = (normSq (row A i ⬝ᵥ v) : ℂ) := by
  have h : (rankOne A i) *ᵥ v = (row A i ⬝ᵥ v) • row A i := by
    rw [rankOne,vecMulVec_mulVec]
    ext j : 1
    exact mul_comm _ _
  have hr : star (row A i) = row A i := by ext j : 1; simp [row]
  rw [h,dotProduct_smul,star_dotProduct,hr,smul_eq_mul,Complex.star_def,mul_conj]

omit [DecidableEq ι] in
theorem pencil_ne (A : Frame ι r) {w : ℂ} (hw : Upper w)
    (x : ι → ℂ) (hx : ∀ i, Closed (x i)) : (pencil A w x).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr h
  have hv' : 0 < ∑ j, normSq (v j) := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => normSq_nonneg _) ⟨j,mem_univ _,normSq_pos.mpr hj⟩
  have hc : (star v ⬝ᵥ (pencil A w x *ᵥ v)).im = 0 := by rw [he]; simp
  simp only [pencil,add_mulVec,smul_mulVec,one_mulVec,sum_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_sum,self_complex,rank_eval,smul_eq_mul,
    add_im,im_sum,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add] at hc
  apply (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hw hv') _)) hc
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (normSq_nonneg _)

lemma pencil_affine (A : Frame ι r) {w : ℂ} (hw : Upper w) :
    Affine (fun x => (pencil A w x).det) := by
  intro x hx i
  let N := pencil A w (Function.update x i 0)
  have hn : IsUnit N.det := by
    apply isUnit_iff_ne_zero.mpr
    apply pencil_ne A hw
    intro j
    by_cases h : j = i <;> simp [h,hx]
    simp [Closed]
  have he (t : ℂ) : pencil A w (Function.update x i t) = N +
      replicateCol Unit (row A i) * replicateRow Unit (t • row A i) := by
    have hr : replicateCol Unit (row A i) * replicateRow Unit (t • row A i) =
        t • rankOne A i := by
      ext j k : 1
      simp [rankOne,Matrix.mul_apply,vecMulVec]
      ring
    have hstep (z : ℂ) : pencil A w (Function.update x i z) =
        (w • (1 : Mat r) + ∑ j ∈ univ.erase i, x j • rankOne A j) + z • rankOne A i := by
      rw [pencil,← Finset.sum_erase_add _ _ (mem_univ i),Function.update_self,← add_assoc]
      congr 2
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hr,hstep]
    unfold N
    rw [hstep,zero_smul,add_zero]
  refine ⟨N.det,N.det * (replicateRow Unit (row A i) * N⁻¹ *
    replicateCol Unit (row A i)) default default,fun t => ?_⟩
  change (pencil A w (Function.update x i t)).det = _
  rw [he,det_add_replicateCol_mul_replicateRow hn,det_unique (n := Unit)]
  have hr : replicateRow Unit (t • row A i) = t • replicateRow Unit (row A i) := rfl
  rw [hr,Matrix.smul_mul,Matrix.smul_mul]
  rw [Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul]
  ring

def gram (A : Frame ι r) (S : Finset ι) := ∑ i ∈ S, rankOne A i
def sample (A : Frame ι r) (S : Finset ι) (z : ℂ) := (gram A S - z • (1 : Mat r)).det
def avg (A : Frame ι r) (B : Finset (Finset ι)) (m : Finset ι → ℝ) (z : ℂ) :=
  ∑ S ∈ B, (m S:ℂ) * sample A S z

theorem rooted (A : Frame ι r) (B : Finset (Finset ι)) (m : Finset ι → ℝ)
    (hs : Stable B m) (hr : ∀ S ∈ B, S.card = r) (z : ℂ) (hz : z.im ≠ 0) :
    avg A B m z ≠ 0 := by
  obtain ⟨w,ρ,hw,hρ,he⟩ := product _ hz
  have hh := merge B m hs _ (pencil_affine A hw) (pencil_ne A hw) ρ hρ
  have hm (S : Finset ι) : (-ρ) • pencil A w (hit ρ S) = gram A S - z • (1 : Mat r) := by
    rw [pencil,smul_add,smul_smul,neg_mul,mul_comm ρ w,he,neg_smul,Finset.smul_sum,
      sub_eq_add_neg,add_comm]
    congr 1
    unfold gram
    rw [← Finset.sum_filter_of_ne (s := univ) (p := fun i => i ∈ S)]
    · simp only [filter_mem_eq_inter,univ_inter]
      apply Finset.sum_congr rfl
      intro i hi
      simp [hit,hi,smul_smul,hρ.ne]
    · intro i _ hi
      by_contra hn
      simp [hit,hn] at hi
  intro h
  apply hh
  have ho : ((-1:ℂ)^r) * ∑ S ∈ B, (m S:ℂ) * ρ^S.card * (pencil A w (hit ρ S)).det =
      avg A B m z := by
    rw [Finset.mul_sum,avg]
    apply Finset.sum_congr rfl
    intro S hS
    rw [sample,← hm,det_smul,Fintype.card_fin,hr S hS,neg_eq_neg_one_mul ρ,mul_pow]
    ring
  exact (mul_eq_zero.mp (ho.trans h)).resolve_left (by simp)

end RA18.Volume
