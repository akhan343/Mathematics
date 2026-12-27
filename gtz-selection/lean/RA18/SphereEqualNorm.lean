module
public import RA18.SphereEquality
@[expose] public section

/-! Equal row lengths and the divisibility obstruction at rank three. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

variable {n r : ℕ}

def EqualLength (U : Frame (Fin n) r) := ∀ i, U i ⬝ᵥ U i=(r:ℝ)/n

def Gate (n : ℕ) (s : Bool) (B : Frame (Fin r) r) :=
    floorAt n B ∧ (s=true → ∀ v, v ≠ 0 →
      v ⬝ᵥ v < (n:ℝ)*((B *ᵥ v) ⬝ᵥ (B *ᵥ v)))

def Selected (s : Bool) (U : Frame (Fin n) r) := ∃ e : Fin r ↪ Fin n, Gate n s (rows U e)

lemma selected_floor {U : Frame (Fin n) r} :
    Selected false U ↔ ∃ e : Fin r ↪ Fin n, inverseBound n (rows U e) := by
  simp only [Selected,Gate,Bool.false_eq_true,false_implies,and_true,floor_iff_inverse]

def directions (U : Frame (Fin n) 3) := Real.sqrt ((n:ℝ)/3) • U

def Balanced (U : Frame (Fin n) 3) := Configuration (directions U) (fun _ => 3/(n:ℝ))

variable {U : Frame (Fin n) 3}

lemma norm_scale (n : ℕ) : Real.sqrt ((n:ℝ)/3)*Real.sqrt ((n:ℝ)/3)=(n:ℝ)/3 := by
  rw [← pow_two,Real.sq_sqrt (by positivity)]

lemma scalar_mass (hn : 0 < n) : 3/(n:ℝ) * ((n:ℝ)/3)=1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp

lemma EqualLength.unit (h : EqualLength U) (hn : 0 < n) : UnitFamily (directions U) := by
  intro i
  have hi := h i
  norm_num at hi
  change (Real.sqrt ((n:ℝ)/3) • U i) ⬝ᵥ (Real.sqrt ((n:ℝ)/3) • U i)=1
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,norm_scale,hi,mul_comm]
  exact scalar_mass hn

lemma scale_isotropic (ho : ortho U) (hn : 0 < n) :
    Volume.isotropic (directions U) (fun _ => 3/(n:ℝ)) := by
  unfold Volume.isotropic
  rw [← ho]
  ext i j
  rw [Matrix.sum_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  change 3/(n:ℝ) * ((Real.sqrt ((n:ℝ)/3)*U k i)*(Real.sqrt ((n:ℝ)/3)*U k j)) = U k i*U k j
  calc
    _ = (3/(n:ℝ) * (Real.sqrt ((n:ℝ)/3)*Real.sqrt ((n:ℝ)/3))) * (U k i*U k j) := by ring
    _ = _ := by rw [norm_scale,scalar_mass hn,one_mul]

lemma direction_energy (U : Frame (Fin n) 3) (e : Fin 3 ↪ Fin n) (x : Vec) :
    3*((rows (directions U) e *ᵥ x) ⬝ᵥ (rows (directions U) e *ᵥ x)) =
      (n:ℝ)*((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) := by
  have he : rows (directions U) e=Real.sqrt ((n:ℝ)/3) • rows U e := rfl
  rw [he,smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc (Real.sqrt _),norm_scale]
  ring

lemma strict_directions (U : Frame (Fin n) 3) :
    Selected true U ↔ StrictWinner (directions U) := by
  constructor
  · rintro ⟨e,_,h⟩
    exact ⟨e,fun x hx => by rw [direction_energy]; exact h rfl x hx⟩
  rintro ⟨e,h⟩
  have hs (x) (hx : x ≠ 0) := h x hx
  simp only [direction_energy] at hs
  refine ⟨e,fun x => ?_,fun _ => hs⟩
  by_cases hx : x=0
  · simp [hx]
  exact (hs x hx).le

theorem rank_three (h : Statement) (hn : 0 < n) (ho : ortho U) (he : EqualLength U) :
    Selected false U := by
  obtain ⟨e,hf⟩ := h _ _ (he.unit hn) (fun _ => by positivity) (scale_isotropic ho hn)
  refine ⟨e,fun x => ?_,by simp⟩
  rw [← direction_energy]
  simpa using hf x

theorem rank_three_strict (h : Fixed.ReducedReplay) (hn : 0 < n) (ho : ortho U)
    (he : EqualLength U) : ¬Selected true U ↔ Balanced U := by
  rw [strict_directions]
  exact equality_of_replay h _ _ (he.unit hn) (fun _ => by positivity) (scale_isotropic ho hn)

theorem Balanced.divides (h : Balanced U) (hn : 0 < n) : 4 ∣ n := by
  classical
  obtain ⟨a,b,c,_,hm,_⟩ := h
  have hh := hm a (Or.inl rfl)
  let L := univ.filter (fun i => Line (directions U i) a)
  have he : (L.card:ℝ)*(3/n)=3/4 := by
    unfold lineMass at hh
    rw [← sum_filter,sum_const,nsmul_eq_mul] at hh
    exact hh
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp at he
  exact ⟨L.card,by exact_mod_cast (show (n:ℝ)=4*L.card by linarith only [he])⟩

#print axioms rank_three
#print axioms rank_three_strict
#print axioms Balanced.divides
end RA18.Sphere
