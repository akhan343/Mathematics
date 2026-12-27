module
public import RA18.Spectral
@[expose] public section

/-! Exact half-energy selection in the canonical realification of
Sidney Holden's three-phase tower. Each boolean index is a single real
coordinate, with false denoting the real part and true the imaginary part. -/
open Matrix Finset
noncomputable section
namespace RA18.Holden

/-- The real two-by-two matrices for multiplication by the three cube roots of unity. -/
def rot (j : Fin 3) (b c : Bool) : ℝ :=
  if b = c then ![(1:ℝ),-1/2,-1/2] j
  else (if b then 1 else -1) * ![0,Real.sqrt 3 / 2,-Real.sqrt 3 / 2] j

lemma phase_identity (b : Bool) (z : ℝ) (y : Bool → ℝ) :
    (∑ j : Fin 3, ((z + ∑ c : Bool, rot j b c * y c) / Real.sqrt 3)^2) =
    z^2 + (∑ c : Bool, (y c)^2) / 2 := by
  have h : Real.sqrt 3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  cases b <;> simp [rot,Fin.sum_univ_succ,div_pow,h]
  · linear_combination (y true ^ 2 / 6) * h
  · linear_combination (y false ^ 2 / 6) * h

/-- Realification of a complex matrix with one component chosen per pair. -/
structure Data where
  I : Type
  J : Type
  fi : Fintype I
  fj : Fintype J
  mat : Matrix (I × Bool) (J × Bool) ℝ
  pick : I → Bool

attribute [local instance] Data.fi Data.fj

abbrev base : Data where
  I := Bool
  J := Unit
  fi := inferInstance
  fj := inferInstance
  mat := Matrix.of fun i j => if i.2 = j.2 then 1 / Real.sqrt 2 else 0
  pick := id

open Classical in
abbrev step (D : Data) : Data where
  I := D.I × Fin 3
  J := D.J ⊕ D.I
  fi := inferInstance
  fj := inferInstance
  mat := Matrix.of fun i j =>
    (Sum.elim (fun a => D.mat (i.1.1,i.2) (a,j.2))
      (fun a => if i.1.1 = a then rot i.1.2 i.2 j.2 else 0) j.1) / Real.sqrt 3
  pick := fun i => D.pick i.1

def tower : ℕ → Data
  | 0 => base
  | k+1 => step (tower k)

def Half (D : Data) : Prop :=
  ∀ (s : Bool) (x : D.J × Bool → ℝ),
    2 * ∑ i : D.I, ((D.mat *ᵥ x) (i, s ^^ D.pick i)) ^ 2 =
      ∑ j, (x j)^2

def Flat (D : Data) : Prop :=
  ∃ x, ∀ i, (D.mat *ᵥ x) i = 1

lemma base_half : Half base := by
  dsimp only [Half,base]
  intro s x
  have h : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  cases s <;> simp [mulVec,dotProduct,Fintype.sum_prod_type,mul_pow,h] <;> ring

lemma base_flat : Flat base := by
  dsimp only [Flat,base]
  refine ⟨fun _ => Real.sqrt 2, ?_⟩
  rintro ⟨i,b⟩
  have h : Real.sqrt 2 ≠ 0 := by positivity
  simp only [mulVec,dotProduct,Fintype.sum_prod_type]
  cases b <;> simp [h]

lemma step_eval (D : Data) (x : (D.J ⊕ D.I) × Bool → ℝ) (i : D.I) (j : Fin 3) (b : Bool) :
    ((step D).mat *ᵥ x) ((i,j),b) =
      ((D.mat *ᵥ fun t => x (Sum.inl t.1,t.2)) (i,b) +
          ∑ c : Bool, rot j b c * x (Sum.inr i,c)) / Real.sqrt 3 := by
  classical
  dsimp only [step,mulVec,dotProduct,of_apply]
  simp only [div_mul_eq_mul_div,
    ← sum_div,Fintype.sum_prod_type,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [sum_comm (s := univ) (t := univ) (f := fun (a : D.I) (c : Bool) =>
    (if i = a then rot j b c else 0) * x (Sum.inr a,c))]
  simp [ite_mul]

lemma step_half {D : Data} (h : Half D) : Half (step D) := by
  intro s x
  let u := fun t : D.J × Bool => x (Sum.inl t.1,t.2)
  change 2 * (∑ i : D.I × Fin 3, ((step D).mat *ᵥ x) (i, s ^^ D.pick i.1) ^ 2) =
    ∑ j : (D.J ⊕ D.I) × Bool, x j ^ 2
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun j : (D.J ⊕ D.I) × Bool => x j ^ 2),
    Fintype.sum_sum_type]
  have eq (i : D.I) : (∑ j : Fin 3, (((step D).mat *ᵥ x) ((i,j), s ^^ D.pick i))^2) =
      ((D.mat *ᵥ u) (i,s ^^ D.pick i))^2 + (∑ c : Bool, x (Sum.inr i,c)^2) / 2 := by
    refine Eq.trans ?_ (phase_identity (s ^^ D.pick i) ((D.mat *ᵥ u) (i,s ^^ D.pick i))
      (fun c => x (Sum.inr i,c)))
    exact sum_congr rfl fun j _ => congrArg (fun z : ℝ => z^2)
      (step_eval D x i j (s ^^ D.pick i))
  simp_rw [eq]
  rw [sum_add_distrib,← sum_div,mul_add,h s u,Fintype.sum_prod_type (fun j => u j ^ 2)]
  dsimp only [u]
  ring

lemma step_flat {D : Data} (h : Flat D) : Flat (step D) := by
  obtain ⟨v,hv⟩ := h
  let x := fun t : (D.J ⊕ D.I) × Bool =>
    Sum.elim (fun a => Real.sqrt 3 * v (a,t.2)) (fun _ => (0:ℝ)) t.1
  refine ⟨x,?_⟩
  rintro ⟨⟨i,j⟩,b⟩
  rw [step_eval]
  have he : (fun t : D.J × Bool => x (Sum.inl t.1,t.2)) = Real.sqrt 3 • v := rfl
  rw [he,mulVec_smul]
  simp [x,hv]

lemma tower_spec (k : ℕ) : Half (tower k) ∧ Flat (tower k) ∧
    Fintype.card (tower k).I = 2*3^k ∧ Fintype.card (tower k).J = 3^k := by
  induction k with
  | zero => exact ⟨base_half,base_flat,by simp [tower,base],by simp [tower,base]⟩
  | succ k ih =>
    obtain ⟨h,g,u,v⟩ := ih
    refine ⟨step_half h,step_flat g,?_,?_⟩
    · change Fintype.card ((tower k).I × Fin 3) = _
      rw [Fintype.card_prod,u,Fintype.card_fin,pow_succ]; ring
    · change Fintype.card ((tower k).J ⊕ (tower k).I) = _
      rw [Fintype.card_sum,u,v,pow_succ]; ring

/-- Adding the two complementary half-energy identities gives an isometry. -/
lemma Half.energy {D : Data} (h : Half D) (x : D.J × Bool → ℝ) :
    ∑ i, ((D.mat *ᵥ x) i)^2 = ∑ j, x j ^ 2 := by
  have pair (i : D.I) : (∑ b : Bool, ((D.mat *ᵥ x) (i,b))^2) =
      ((D.mat *ᵥ x) (i,false ^^ D.pick i))^2 + ((D.mat *ᵥ x) (i,true ^^ D.pick i))^2 := by
    cases D.pick i <;> simp [add_comm]
  rw [Fintype.sum_prod_type]
  simp_rw [pair]
  rw [sum_add_distrib]
  linarith [h false x,h true x]

def rowTag (k : ℕ) : Fin (4*3^k) ≃ (tower k).I × Bool :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod,(tower_spec k).2.2.1,Fintype.card_bool]
    ring)).symm

def colTag (k : ℕ) : Fin (2*3^k) ≃ (tower k).J × Bool :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod,(tower_spec k).2.2.2,Fintype.card_bool]
    ring)).symm

def pairTag (k : ℕ) : Fin (2*3^k) ≃ (tower k).I :=
  (Fintype.equivFinOfCardEq (tower_spec k).2.2.1).symm

def realified (k : ℕ) : Frame (Fin (4*3^k)) (2*3^k) :=
  (tower k).mat.submatrix (rowTag k) (colTag k)

def select (k : ℕ) (s : Bool) : Fin (2*3^k) ↪ Fin (4*3^k) where
  toFun i := (rowTag k).symm (pairTag k i, s ^^ (tower k).pick (pairTag k i))
  inj' := fun _ _ h => (pairTag k).injective
    (congrArg Prod.fst ((rowTag k).symm.injective h))

lemma reindex (k : ℕ) (x : Fin (2*3^k) → ℝ) (i : Fin (4*3^k)) :
    (realified k *ᵥ x) i =
      ((tower k).mat *ᵥ fun j => x ((colTag k).symm j)) (rowTag k i) := by
  unfold mulVec dotProduct
  simpa only [realified,submatrix_apply,Equiv.symm_apply_apply] using
    (colTag k).sum_comp (fun j => (tower k).mat (rowTag k i) j * x ((colTag k).symm j))

lemma iso_energy (k : ℕ) (x : Fin (2*3^k) → ℝ) :
    (realified k *ᵥ x) ⬝ᵥ (realified k *ᵥ x) = x ⬝ᵥ x := by
  let v := fun j => x ((colTag k).symm j)
  simp only [dotProduct,← sq,reindex]
  exact ((rowTag k).sum_comp (fun i => (((tower k).mat *ᵥ v) i)^2)).trans
    (((tower_spec k).1.energy v).trans ((colTag k).symm.sum_comp (fun j => x j^2)))

lemma isometry (k : ℕ) : ortho (realified k) := by
  let U := realified k
  have hxy (x y : Fin (2*3^k) → ℝ) : (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
    have h := iso_energy k (x+y)
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,iso_energy,iso_energy,
      add_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_comm (realified k *ᵥ y) (realified k *ᵥ x),dotProduct_comm y x] at h
    unfold U
    linarith
  unfold ortho
  ext i j
  simpa [U,Matrix.mul_apply,dotProduct,Matrix.one_apply,Pi.single_apply,ite_mul,eq_comm] using
    hxy (Pi.single i 1) (Pi.single j 1)

lemma select_energy (k : ℕ) (s : Bool) (x : Fin (2*3^k) → ℝ) :
    2 * ((rows (realified k) (select k s) *ᵥ x) ⬝ᵥ (rows (realified k) (select k s) *ᵥ x)) =
      x ⬝ᵥ x := by
  let v := fun j => x ((colTag k).symm j)
  let f := fun i => (((tower k).mat *ᵥ v) (i,s ^^ (tower k).pick i))^2
  change 2 * ∑ i, (realified k *ᵥ x) (select k s i) * (realified k *ᵥ x) (select k s i) =
    x ⬝ᵥ x
  have he (i) : rowTag k (select k s i) = (pairTag k i,s ^^ (tower k).pick (pairTag k i)) :=
    (rowTag k).apply_symm_apply _
  simp only [dotProduct,← sq,reindex,he]
  exact (congrArg (fun z : ℝ => 2*z) ((pairTag k).sum_comp f)).trans
    (((tower_spec k).1 s v).trans ((colTag k).symm.sum_comp (fun j => x j^2)))

/-- The two complementary selections have squared inverse bound 2.
A single nonzero input attains equality for *every* selection. -/
theorem optimal (k : ℕ) :
    ortho (realified k) ∧
    (∀ s, inverseBound 2 (rows (realified k) (select k s))) ∧
    ∃ x, 0 < x ⬝ᵥ x ∧ ∀ e,
      x ⬝ᵥ x = 2 * ((rows (realified k) e *ᵥ x) ⬝ᵥ (rows (realified k) e *ᵥ x)) := by
  refine ⟨isometry k, fun s => floor_iff_inverse.mp ?_, ?_⟩
  · intro x
    rw [Nat.cast_ofNat,select_energy]
  · obtain ⟨v,hv⟩ := (tower_spec k).2.1
    let x := fun j => v (colTag k j)
    have hx (i : Fin (4*3^k)) : (realified k *ᵥ x) i = 1 := by
      rw [reindex]
      simpa only [x,Equiv.apply_symm_apply] using hv (rowTag k i)
    have en : x ⬝ᵥ x = 4*3^k := by
      rw [← iso_energy]
      simp [dotProduct,hx]
    refine ⟨x, en.symm ▸ (by positivity), ?_⟩
    intro e
    change x ⬝ᵥ x = 2 * ∑ i, (realified k *ᵥ x) (e i) * (realified k *ᵥ x) (e i)
    rw [en]
    simp [hx]
    ring

#print axioms optimal
end RA18.Holden
