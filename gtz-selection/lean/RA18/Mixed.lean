module
public import RA18.Delete
@[expose] public section
/-! Polarization of the three by three determinant and finite third moments. -/
open Matrix Finset
noncomputable section
namespace RA18.Cubic
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {𝕜 : Type} [CommRing 𝕜]
abbrev M (𝕜 : Type) := Matrix (Fin 3) (Fin 3) 𝕜
def mix (A B C : M 𝕜) :=
  (A+B+C).det - (A+B).det - (A+C).det - (B+C).det + A.det+B.det+C.det
def point (x : Fin 3 → 𝕜) := vecMulVec x x

lemma swap (A B C : M 𝕜) : mix A B C = mix B A C := by
  unfold mix
  rw [add_comm B A]
  ring

lemma last (A B C : M 𝕜) : mix A B C = mix A C B := by
  unfold mix
  rw [show A+B+C = A+C+B by abel,add_comm B C]
  ring

lemma diag (A : M 𝕜) : mix A A A = 6*A.det := by
  simp only [mix,det_fin_three,Matrix.add_apply]
  ring

lemma add (A B C D : M 𝕜) : mix (A+B) C D = mix A C D + mix B C D := by
  simp only [mix,det_fin_three,Matrix.add_apply]
  ring

lemma scale (t : 𝕜) (A B C : M 𝕜) : mix (t • A) B C = t * mix A B C := by
  simp only [mix,det_fin_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma repeated (x : Fin 3 → 𝕜) (A : M 𝕜) : mix (point x) (point x) A = 0 := by
  simp only [mix,point,det_fin_three,Matrix.add_apply,vecMulVec,Matrix.of_apply]
  ring

lemma three_points (x y z : Fin 3 → 𝕜) :
    (point x + point y + point z).det = mix (point x) (point y) (point z) := by
  simp only [mix,point,det_fin_three,Matrix.add_apply,vecMulVec,Matrix.of_apply]
  ring

lemma shift {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] (x y z : Fin 3 → 𝕜) (G : M 𝕜) (t : 𝕜) :
    (point x + point y + point z - t • G).det =
      mix (point x) (point y) (point z) - t * (mix (point x) (point y) G +
        mix (point x) (point z) G + mix (point y) (point z) G)
      + t^2 * (mix (point x) G G + mix (point y) G G + mix (point z) G G) / (2:𝕜)
      - t^3 * G.det := by
  simp only [mix,point,det_fin_three,Matrix.add_apply,Matrix.sub_apply,vecMulVec,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul]
  field_simp
  ring

variable {ι : Type}

lemma mixSum (s : Finset ι) (A : ι → M 𝕜) (X Y : M 𝕜) :
    mix (∑ i ∈ s, A i) X Y = ∑ i ∈ s, mix (A i) X Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mix]; ring
  | @insert i s hi ih =>
    rw [sum_insert hi,add,ih,sum_insert hi]

lemma mixSum3 (s : Finset ι) (A : ι → M 𝕜) (m : ι → 𝕜) :
    6*(∑ i ∈ s, m i • A i).det =
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, m i*m j*m k*mix (A i) (A j) (A k) := by
  rw [← diag,mixSum]
  apply sum_congr rfl
  intro i _
  rw [swap,mixSum]
  apply sum_congr rfl
  intro j _
  rw [last,swap,mixSum]
  apply sum_congr rfl
  intro k _
  rw [scale,swap,scale,last,swap,scale,last]
  ring

variable [DecidableEq ι]

lemma triple_count (s : Finset ι) (F : ι → ι → ι → 𝕜)
    (hs : ∀ i j k, F i j k = F j i k)
    (hl : ∀ i j k, F i j k = F i k j)
    (hz : ∀ i k, F i i k = 0) (f : Finset ι → 𝕜)
    (he : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      f {i,j,k} = F i j k) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, F i j k = 6 * ∑ S ∈ powersetCard 3 s, f S := by
  let G (S : Finset ι) (i j k : ι) := if ({i,j,k} : Finset ι) = S then F i j k else 0
  have zero (i j k : ι) (h : ¬(i ≠ j ∧ i ≠ k ∧ j ≠ k)) : F i j k = 0 := by
    by_cases hij : i = j
    · exact hij ▸ hz i k
    by_cases hik : i = k
    · subst k; rw [hl,hz]
    have : j = k := by tauto
    subst k; rw [hs,hl,hz]
  have h1 (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (k : ι) (hk : k ∈ s) :
      F i j k = ∑ S ∈ powersetCard 3 s, G S i j k := by
    by_cases hh : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · have hm : ({i,j,k} : Finset ι) ∈ powersetCard 3 s := by
        rw [mem_powersetCard]
        exact ⟨by simp [Finset.insert_subset_iff,hi,hj,hk],card_eq_three.mpr ⟨i,j,k,hh.1,hh.2.1,hh.2.2,rfl⟩⟩
      simp [G,hm]
    simp [G,zero _ _ _ hh]
  have h2 (S : Finset ι) (hS : S ∈ powersetCard 3 s) :
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, G S i j k = 6 * f S := by
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hS
    have hsum : ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, G S i j k =
        ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, F i j k := by
      have hg (i j k : ι) : G S i j k =
          if i ∈ S then if j ∈ S then if k ∈ S then F i j k else 0 else 0 else 0 := by
        by_cases hh : i ≠ j ∧ i ≠ k ∧ j ≠ k
        · have h3 : ({i,j,k} : Finset ι) = S ↔ i ∈ S ∧ j ∈ S ∧ k ∈ S := by
            constructor
            · intro e; rw [← e]; simp
            rintro ⟨hi,hj,hk⟩
            apply eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,hi,hj,hk])
            rw [hc,card_eq_three.mpr ⟨i,j,k,hh.1,hh.2.1,hh.2.2,rfl⟩]
          simp only [G,h3]
          split_ifs <;> tauto
        simp [G,zero _ _ _ hh]
      simp_rw [hg]
      have hf : s.filter (· ∈ S) = S := by ext; simp; exact fun h => hu h
      simp only [sum_ite_irrel,sum_const_zero,← sum_filter,hf]
    rw [hsum]
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hc
    rw [he i (hu (by simp)) j (hu (by simp)) k (hu (by simp)) hij hik hjk]
    have h0 (a b : ι) : F a b a = 0 := by rw [hl,hz]
    have h0' (a b : ι) : F a b b = 0 := by rw [hs,h0]
    simp [sum_insert,hij,hik,hjk,hz,h0,h0']
    rw [hl i k j,hs j i k,hl j k i,hs j i k,hs k i j,hl i k j,hl k j i,hs k i j,hl i k j]
    ring
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ S ∈ powersetCard 3 s, G S i j k :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl (h1 i hi j hj)
    _ = _ := by
      refine Eq.trans ?_ (sum_congr rfl h2)
      conv_lhs =>
        enter [2,i,2,j]
        rw [sum_comm]
      conv_lhs =>
        enter [2,i]
        rw [sum_comm]
      rw [sum_comm]

end RA18.Cubic
