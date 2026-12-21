module
public import SP03.RankProfiles

/-! Lower estimates for the discriminant from the convolution of central counts. -/
@[expose] public section
noncomputable section
namespace SP03.Series
variable {m n : ℕ}

def collisions (A : Fin (m+1) → ℕ) :=
  ∑ i, A i * 2^(m-i.val) * (2^(m-i.val)-1)

theorem collisions_mono {A B : Fin (m+1) → ℕ} (h : ∀ i, A i ≤ B i) :
    collisions A ≤ collisions B :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h i))

theorem collisions_add (A : Fin (m+1) → ℕ) :
    collisions A + rankForm A 1 2 = rankForm A 1 4 := by
  simp only [collisions,rankForm,Nat.cast_id,one_pow,mul_one,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have l : 1 ≤ (2:ℕ)^(m-i.val) := by exact Nat.one_le_pow _ _ (by decide)
  rw [← show 2*2= (4:ℕ) by decide,mul_pow,← mul_assoc,
    Nat.mul_sub,mul_one,Nat.sub_add_cancel (by exact Nat.le_mul_of_pos_right _ l)]

theorem count_at_two (m : ℕ) : rankForm (counts m) 1 2 = edDegree m := by
  rw [degree_centre]
  simp only [rankForm,counts,Nat.cast_id,one_pow,mul_one]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem count_at_four (m : ℕ) :
    rankForm (counts m) 1 4 = collisionCount m + edDegree m := by
  rw [← collisions_add,count_at_two]
  rfl

theorem collision_product (m n : ℕ) :
    collisionCount m * collisionCount n + collisionCount m * edDegree n +
      edDegree m * collisionCount n ≤ collisionCount (m+n) := by
  let A := fun i : Fin (m+n+1) => convolution (counts m) (counts n) i.val
  have g : collisions A ≤ collisionCount (m+n) :=
    collisions_mono (B:=counts (m+n)) fun i => centre_convolution m n i.val
  have e := collisions_add A
  unfold A at e
  rw [rankForm_mul,rankForm_mul,count_at_two,count_at_two,count_at_four,count_at_four,
      add_mul,mul_add,mul_add] at e
  unfold A at g
  omega

def collisionFloor (m : ℕ) :=
  44^(m/2) * 6^(m%2) - 24^(m/2) * 4^(m%2)

theorem collision_paired (m : ℕ) : collisionFloor m ≤ collisionCount m := by
  have e := collisions_add (pairProfile m)
  rw [pairProfile_form,pairProfile_form] at e
  norm_num at e
  have g : collisions (pairProfile m) ≤ collisionCount m :=
    collisions_mono (B:=counts m) (pairProfile_le m)
  unfold collisionFloor
  omega

theorem discriminant_paired {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    (φ : DataField m →+* F) (g : ∀ i, φ (dataVar m i)=rescaled U i.1 i.2) :
    (blowup φ).discr ≠ 0 ∧ (collisionFloor m : ℚ) ≤ (blowup φ).discr.order := by
  obtain ⟨n,e⟩ := discriminant_order a φ g
  exact ⟨n,by rw [e]; exact_mod_cast collision_paired m⟩

theorem collision_four_paired : 1360 ≤ collisionCount 4 := collision_paired 4

end SP03.Series
end
