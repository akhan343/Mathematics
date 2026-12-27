module
public import RA18.Rational
@[expose] public section
/-! From an isometry with a margin to bounded integers. -/
open Matrix Finset
noncomputable section
namespace RA18.Grid
variable {n r : ℕ}

def digit (n : ℕ) (x : ℝ) : ℤ := round ((n:ℝ)^4 * x)
def approx (n : ℕ) (x : ℝ) : ℝ := (digit n x : ℝ) / (n:ℝ)^4
def step (n : ℕ) : ℝ := 1 / (2 * (n:ℝ)^4)
def err (n : ℕ) : ℝ := n * step n

lemma small (hn : 8 ≤ n) : 0 < err n ∧ err n ≤ 1/100 := by
  have h : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hh : (8:ℝ)^3 ≤ (n:ℝ)^3 := by gcongr
  unfold err step
  constructor
  · positivity
  field_simp
  linarith

lemma entry (hn : 8 ≤ n) (x : ℝ) : |approx n x - x| ≤ step n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh : (n:ℝ)^4 ≠ 0 := by positivity
  have he : x - approx n x = ((n:ℝ)^4*x-digit n x)/(n:ℝ)^4 := by
    unfold approx
    field_simp
  rw [abs_sub_comm,he,abs_div,abs_of_pos (pow_pos hp _),step]
  calc
    _ ≤ (1 / 2) / (n:ℝ)^4 := div_le_div_of_nonneg_right (abs_sub_round _) (by positivity)
    _ = _ := by field_simp

lemma bound (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) : |digit n x| ≤ (n:ℤ)^4 := by
  have hh := abs_le.mp (abs_sub_round ((n:ℝ)^4*x))
  have hs := abs_le.mp hx
  have ht := mul_le_mul_of_nonneg_left hs.1 (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ _) 4)
  have hu := mul_le_mul_of_nonneg_left hs.2 (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ _) 4)
  rw [abs_le,digit]
  have h₁ : -(n:ℝ)^4 - 1 < round ((n:ℝ)^4*x) := by linarith
  have h₂ : (round ((n:ℝ)^4*x) : ℝ) < (n:ℝ)^4 + 1 := by linarith
  have H₁ : -(n:ℤ)^4 - 1 < round ((n:ℝ)^4*x) := by exact_mod_cast h₁
  have H₂ : round ((n:ℝ)^4*x) < (n:ℤ)^4 + 1 := by exact_mod_cast h₂
  omega


lemma component {x : Fin r → ℝ} (hx : x ⬝ᵥ x = 1) (i : Fin r) : |x i| ≤ 1 := by
  apply abs_le.mpr
  apply abs_le_of_sq_le_sq' _ zero_le_one
  rw [one_pow,← hx,sq]
  exact single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg _) (mem_univ i)

lemma energy_le (hn : 8 ≤ n) (x : Fin r → ℝ) :
    (fun i => approx n (x i) - x i) ⬝ᵥ (fun i => approx n (x i) - x i) ≤
    (r:ℝ) * step n ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin r, step n ^ 2 := by
      exact sum_le_sum fun i _ => by
        rw [← sq]
        exact sq_le_sq.mpr ((entry hn _).trans (le_abs_self _))
    _ = _ := by simp

lemma error_vec (hn : 8 ≤ n) (hr : r ≤ n) (x : Fin r → ℝ) :
    (fun i => approx n (x i) - x i) ⬝ᵥ (fun i => approx n (x i) - x i) ≤ err n ^ 2 := by
  refine (energy_le hn x).trans ?_
  rw [err,mul_pow]
  have h : (r:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (hr.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n))
  gcongr

lemma error_op (hn : 8 ≤ n) (hr : r ≤ n) (U : Frame (Fin n) r)
    (x : Fin r → ℝ) :
    let E := U.map (approx n) - U
    (E *ᵥ x) ⬝ᵥ (E *ᵥ x) ≤ err n ^ 2 * (x ⬝ᵥ x) := by
  intro E
  calc
    _ ≤ ∑ _ : Fin n, ((r:ℝ) * step n ^ 2) * (x ⬝ᵥ x) := by
      refine sum_le_sum fun i _ => ?_
      have h : (E i ⬝ᵥ x)^2 ≤ (E i ⬝ᵥ E i) * (x ⬝ᵥ x) := by
        simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (E i) x
      rw [sq] at h
      exact h.trans (mul_le_mul_of_nonneg_right (energy_le hn (U i)) (self_nn x))
    _ = ((n:ℝ)*r*step n ^ 2) * (x ⬝ᵥ x) := by simp; ring
    _ ≤ _ := by
      rw [err,mul_pow,sq (n:ℝ)]
      have hs := self_nn x
      gcongr

lemma full_approx (hn : 8 ≤ n) (hr : r ≤ n) (U : Frame (Fin n) r) (ho : ortho U) :
    full (U.map (approx n)) := by
  intro x y h
  have he := error_op hn hr U (x-y)
  dsimp only at he
  rw [sub_mulVec,mulVec_sub,h,sub_self,zero_sub,neg_dotProduct,dotProduct_neg,neg_neg,
      norm_eq ho] at he
  have e := small hn
  have he' : err n ^ 2 < 1 := by nlinarith [e.1,e.2]
  by_contra hne
  exact (mul_lt_of_lt_one_left (self_pos (sub_ne_zero.mpr hne)) he').not_ge he

lemma perturb {a b : Fin r → ℝ} (ha : a ⬝ᵥ a ≤ 1) {e : ℝ} (he : 0 < e)
    (hb : (b-a) ⬝ᵥ (b-a) ≤ e^2) :
    |b ⬝ᵥ b - a ⬝ᵥ a| ≤ 2 * e + e^2 := by
  have h : (a ⬝ᵥ (b-a))^2 ≤ (a ⬝ᵥ a) * ((b-a) ⬝ᵥ (b-a)) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ a (b-a)
  have h' := abs_le_of_sq_le_sq' (h.trans
    (mul_le_of_le_one_left (self_nn (b-a)) ha |>.trans hb)) he.le
  have eq : b ⬝ᵥ b - a ⬝ᵥ a = (b-a) ⬝ᵥ (b-a) + 2 * (a ⬝ᵥ (b-a)) := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm b a]
    ring
  rw [eq,abs_le]
  constructor <;> linarith [self_nn (b-a),sq_nonneg e]

lemma distance (hn : 8 ≤ n) (hr : r ≤ n) (U : Frame (Fin n) r) (ho : ortho U)
    (x : Fin r → ℝ) (hx : x ⬝ᵥ x = 1) :
    let a := U *ᵥ x
    let b := (U.map (approx n)) *ᵥ (fun i => approx n (x i))
    (b-a) ⬝ᵥ (b-a) ≤ (5/2 * err n)^2 := by
  let y := fun i => approx n (x i)
  let F := U.map (approx n)
  have hy : (y-x) ⬝ᵥ (y-x) ≤ err n ^ 2 := error_vec hn hr x
  have he := small hn
  have hy' := (abs_le.mp (perturb hx.le he.1 hy)).2
  have hy'' : y ⬝ᵥ y ≤ 11/10 := by nlinarith [he.1,he.2]
  have ho' := error_op hn hr U y
  let a := (F-U) *ᵥ y
  let b := U *ᵥ (y-x)
  have bound_a : a ⬝ᵥ a ≤ err n^2 * (11/10) :=
    ho'.trans (mul_le_mul_of_nonneg_left hy'' (sq_nonneg _))
  have bound_b : b ⬝ᵥ b ≤ err n^2 := (norm_eq ho _).trans_le hy
  have eq : F *ᵥ y - U *ᵥ x = a+b := by
    unfold a b
    rw [sub_mulVec,mulVec_sub]
    abel
  have ha := self_nn (a-b)
  change (F *ᵥ y - U *ᵥ x) ⬝ᵥ (F *ᵥ y - U *ᵥ x) ≤ _
  rw [eq,add_dotProduct,dotProduct_add,dotProduct_add]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub] at ha
  linarith [sq_nonneg (err n)]

lemma restrict (e : Fin r ↪ Fin n) (v : Fin n → ℝ) :
    (v ∘ e) ⬝ᵥ (v ∘ e) ≤ v ⬝ᵥ v := by
  calc
    _ = ∑ i ∈ univ.image e, v i * v i := (sum_image e.injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_self_nonneg _)

lemma total_error (hn : 8 ≤ n) :
    ((n:ℝ)+1) * (2 * (5/2 * err n) + (5/2 * err n)^2) ≤ 1/(2*(n:ℝ)) := by
  have h := small hn
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  calc
    _ ≤ ((n:ℝ)+1) * (6 * err n) := mul_le_mul_of_nonneg_left
          (by nlinarith [h.1,h.2]) (by positivity)
    _ ≤ _ := by
      unfold err step
      field_simp
      nlinarith

lemma gap_approx (hn : 8 ≤ n) (hr : r ≤ n) (U : Frame (Fin n) r) (ho : ortho U)
    (e : Fin r ↪ Fin n) (x : Fin r → ℝ) (hx : x ⬝ᵥ x = 1)
    (hg : gap U e x ≤ -1 / (n:ℝ)) :
    gap (U.map (approx n)) e (fun i => approx n (x i)) ≤ -1/(2*(n:ℝ)) := by
  let a := U *ᵥ x
  let b := (U.map (approx n)) *ᵥ (fun i => approx n (x i))
  have ha : a ⬝ᵥ a = 1 := (norm_eq ho x).trans hx
  have hi : 0 < 5/2 * err n := mul_pos (by norm_num) (small hn).1
  have hd : (b-a) ⬝ᵥ (b-a) ≤ (5/2 * err n)^2 := distance hn hr U ho x hx
  have h₁ := (abs_le.mp (perturb ha.le hi hd)).1
  have hd' : (b ∘ e - a ∘ e) ⬝ᵥ (b ∘ e - a ∘ e) ≤ (5/2 * err n)^2 :=
    (restrict e (b-a)).trans hd
  have h₂ := (abs_le.mp (perturb ((restrict e a).trans ha.le) hi hd')).2
  change (n:ℝ) * ((a ∘ e) ⬝ᵥ (a ∘ e)) - a ⬝ᵥ a ≤ _ at hg
  change (n:ℝ) * ((b ∘ e) ⬝ᵥ (b ∘ e)) - b ⬝ᵥ b ≤ _
  have he : -1 / (n:ℝ) + 1/(2*(n:ℝ)) = -1/(2*(n:ℝ)) := by
    have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    field_simp
    ring
  rw [← he]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n),hg,total_error hn]


def good (Z : Matrix (Fin n) (Fin r) ℤ) : Prop :=
  (∀ i j, |Z i j| ≤ (n:ℤ)^4) ∧ (Zᵀ * Z).det ≠ 0 ∧
  ∀ e : Fin r ↪ Fin n, ∃ v : Fin r → ℤ, (∀ j, |v j| ≤ (n:ℤ)^4) ∧
    2 * gap Z e v ≤ -(n:ℤ)^15

theorem sound {Z : Matrix (Fin n) (Fin r) ℤ} (hn : 0 < n) (h : good Z) :
    ¬ statement n r := by
  let A : Matrix (Fin n) (Fin r) ℚ := Z.map (Int.castRingHom ℚ)
  apply certificate_sound (A := A)
  constructor
  · have eq : (Aᵀ * A).det = ((Zᵀ * Z).det : ℚ) := by
      change _ = Int.castRingHom ℚ _
      rw [RingHom.map_det]
      change _ = ((Zᵀ * Z).map (Int.castRingHom ℚ)).det
      rw [Matrix.map_mul]
      rfl
    rw [eq]
    exact_mod_cast h.2.1
  intro e
  obtain ⟨x,_,hx⟩ := h.2.2 e
  refine ⟨fun j => (x j:ℚ),?_⟩
  have eq : gap A e (fun j => (x j:ℚ)) = (gap (R := ℤ) Z e x : ℚ) := by
    simp [gap,A,rows,dotProduct,mulVec]
  rw [eq]
  have hp : 0 < (n:ℤ)^15 := by positivity
  have hg : gap Z e x < 0 := by linarith
  exact_mod_cast hg

lemma scale_up (U : Frame (Fin n) r) (hn : 8 ≤ n)
    (x : Fin r → ℝ) (e : Fin r ↪ Fin n) :
    (gap (R := ℤ) (U.map (digit n)) e (fun j => digit n (x j)) : ℝ) =
    (n:ℝ)^16 * gap (U.map (approx n)) e (fun j => approx n (x j)) := by
  let A := U.map (fun x => (digit n x : ℝ))
  let b := fun j => (digit n (x j):ℝ)
  have eq : (gap (R := ℤ) (U.map (digit n)) e (fun j => digit n (x j)) : ℝ) =
      gap A e b := by simp [gap,A,b,rows,dotProduct,mulVec]
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ha : A = (n:ℝ)^4 • U.map (approx n) := by
    ext i j
    simp [A,approx]
    field_simp
  have hb : b = (n:ℝ)^4 • (fun j => approx n (x j)) := by
    ext j
    simp [b,approx]
    field_simp
  rw [eq,ha,hb]
  simp only [gap,rows,Matrix.submatrix_smul,Pi.smul_apply,smul_mulVec,mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul]
  ring

theorem certificate (hn : 8 ≤ n) (hr : r ≤ n) (U : Frame (Fin n) r) (ho : ortho U)
    (h : ∀ e : Fin r ↪ Fin n, ∃ x : Fin r → ℝ,
      x ⬝ᵥ x = 1 ∧ gap U e x ≤ -1 / (n:ℝ)) :
    good (U.map (digit n)) ∧ (Set.range (U.map (digit n))).ncard ≤ (Set.range U).ncard := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j
    refine bound n _ (component (x := U.col j) ?_ i)
    have hh := norm_eq ho (Pi.single j 1)
    simpa [mulVec_single_one,dotProduct_single] using hh
  · let Z := U.map (digit n)
    let A := Z.map (Int.castRingHom ℝ)
    have ha : A = (n:ℝ)^4 • U.map (approx n) := by
      ext i j
      simp [A,Z,approx]
      field_simp
    have hf : full A := by
      rw [ha]
      intro x y hxy
      rw [smul_mulVec,smul_mulVec] at hxy
      apply full_approx hn hr U ho
      exact smul_right_injective _ (by positivity : (n:ℝ)^4 ≠ 0) hxy
    have eq : (Aᵀ * A).det = ((Zᵀ * Z).det : ℝ) := by
      change _ = Int.castRingHom ℝ _
      rw [RingHom.map_det]
      change _ = ((Zᵀ * Z).map (Int.castRingHom ℝ)).det
      rw [Matrix.map_mul]
      rfl
    have hd := full_iff.mp hf
    rw [eq] at hd
    exact_mod_cast hd
  · intro e
    obtain ⟨x,hx,hg⟩ := h e
    refine ⟨fun j => digit n (x j),fun j => bound n _ (component hx j),?_⟩
    have he : 2 * (gap (R := ℤ) (U.map (digit n)) e (fun j => digit n (x j)) : ℝ) ≤
        -(n:ℝ)^15 := by
      rw [scale_up U hn]
      calc
        _ ≤ 2 * ((n:ℝ)^16 * (-1/(2*(n:ℝ)))) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (gap_approx hn hr U ho e x hx hg) (by positivity))
                (by positivity)
        _ = _ := by field_simp
    exact_mod_cast he
  · let f : (Fin r → ℝ) → (Fin r → ℤ) := fun v j => digit n (v j)
    have hh : Set.range (U.map (digit n)) = f '' Set.range U := by
      exact Set.range_comp f (fun i => U i)
    rw [hh]
    exact Set.ncard_image_le (Set.finite_range (fun i => U i))

#print axioms sound
#print axioms certificate


end RA18.Grid
