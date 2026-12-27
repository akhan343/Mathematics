module
public import RA18.SphereRank
@[expose] public section

/-! An unconditional tetrahedral construction for every positive multiple of four. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def cube : Fin 4 → Vec :=
  ![![-1,1,1], ![1,-1,1], ![1,1,-1], ![-1,-1,-1]]

def tet (i : Fin 4) : Vec := (Real.sqrt 3)⁻¹ • cube i

lemma cube_dot (i j : Fin 4) : cube i ⬝ᵥ cube j = if i=j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;> norm_num [cube,dotProduct,Fin.sum_univ_three]

lemma cube_ortho (i j : Fin 3) : ∑ k, cube k i*cube k j = if i=j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [cube,Fin.sum_univ_succ]

lemma tet_dot (i j : Fin 4) : tet i ⬝ᵥ tet j = if i=j then 1 else -1/3 := by
  rw [tet,tet,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← mul_inv,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),cube_dot]
  split <;> norm_num

lemma tet_regular : Regular (tet 0) (tet 1) (tet 2) := by
  constructor <;> norm_num [tet_dot]

lemma tet_fourth : fourthRow (tet 0) (tet 1) (tet 2)=tet 3 := by
  have he : -(cube 0+cube 1+cube 2) = cube 3 := by
    ext i
    fin_cases i <;> norm_num [cube]
  rw [fourthRow,tet,tet,tet,tet,← he,smul_neg,smul_add,smul_add]

lemma tet_line (i : Fin 4) : VertexLine (tet 0) (tet 1) (tet 2) (tet i) := by
  refine ⟨tet i,?_,Or.inl rfl⟩
  unfold Vertex
  rw [tet_fourth]
  fin_cases i <;> simp

variable {n d r : ℕ}

def cubeFrame (e : Fin n ≃ Fin 4 × Fin d) : Frame (Fin n) 3 :=
  Matrix.of fun i => (Real.sqrt (n:ℝ))⁻¹ • cube (e i).1

lemma cube_scale (n : ℕ) : (Real.sqrt (n:ℝ))⁻¹*(Real.sqrt (n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by
  rw [← mul_inv,← pow_two,Real.sq_sqrt (by positivity)]

lemma cubeFrame_equal (e : Fin n ≃ Fin 4 × Fin d) : EqualLength (cubeFrame e) := by
  intro i
  change ((Real.sqrt (n:ℝ))⁻¹ • cube (e i).1) ⬝ᵥ ((Real.sqrt (n:ℝ))⁻¹ • cube (e i).1)=_
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,cube_scale,cube_dot,ite_eq_left rfl,div_eq_inv_mul]
  norm_num

lemma cubeFrame_ortho (e : Fin n ≃ Fin 4 × Fin d) (hn : 0 < n) (hd : n=4*d) :
    ortho (cubeFrame e) := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have he : (n:ℝ)=4*d := by exact_mod_cast hd
  ext i j
  let f := fun p : Fin 4 × Fin d => (n:ℝ)⁻¹*(cube p.1 i*cube p.1 j)
  have h1 : ((cubeFrame e)ᵀ * cubeFrame e) i j = ∑ p, f (e p) := by
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    change ((Real.sqrt (n:ℝ))⁻¹ * cube (e k).1 i) *
      ((Real.sqrt (n:ℝ))⁻¹ * cube (e k).1 j) = (n:ℝ)⁻¹*(cube (e k).1 i*cube (e k).1 j)
    rw [← cube_scale n]
    ring
  rw [h1,e.sum_comp f,Fintype.sum_prod_type,Matrix.one_apply]
  simp only [f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,cube_ortho]
  split
  · field_simp
    linarith only [he]
  ring

lemma cubeFrame_direction (e : Fin n ≃ Fin 4 × Fin d) (hn : 0 < n) (i : Fin n) :
    directions (cubeFrame e) i=tet (e i).1 := by
  have hp := Real.sqrt_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn)
  change Real.sqrt ((n:ℝ)/3) • ((Real.sqrt (n:ℝ))⁻¹ • cube (e i).1) = _
  rw [smul_smul,tet,Real.sqrt_div (by positivity)]
  congr 1
  field_simp

theorem cubeFrame_sharp (e : Fin n ≃ Fin 4 × Fin d) (hn : 0 < n) :
    Selected false (cubeFrame e) ∧ ¬Selected true (cubeFrame e) := by
  let U := cubeFrame e
  have hU : EqualLength U := cubeFrame_equal e
  have hu := hU.unit hn
  have hdir := cubeFrame_direction e hn
  have hv (i) : VertexLine (tet 0) (tet 1) (tet 2) (directions U i) := by
    rw [show U=cubeFrame e from rfl,hdir]
    exact tet_line _
  constructor
  · have hd : 0 < d := (e ⟨0,hn⟩).2.pos
    have hm (i : Fin 4) : Members (directions U) (tet i) := by
      refine ⟨e.symm (i,⟨0,hd⟩),Or.inl ?_⟩
      rw [show U=cubeFrame e from rfl,hdir,e.apply_symm_apply]
    obtain ⟨g,hg⟩ := winner_of_members (hm 0) (hm 1) (hm 2)
      (good_triple tet_regular.aa tet_regular.bb tet_regular.cc
        (by rw [tet_regular.ab]; norm_num)
        (by rw [tet_regular.ab,tet_regular.ac,tet_regular.bc]; norm_num [F]))
    refine ⟨g,fun x => ?_,by simp⟩
    rw [← direction_energy]
    simpa using hg x
  rw [strict_directions]
  rintro ⟨g,hg⟩
  have hh := tet_regular.safe_vertices (hv (g 0)) (hv (g 1)) (hv (g 2))
  change Strict (rows (directions U) g) at hg
  rw [show rows (directions U) g=tri (directions U (g 0)) (directions U (g 1))
    (directions U (g 2)) by ext i j; fin_cases i <;> rfl] at hg
  exact hh.no_strict (hu _) (hu _) (hu _) hg

theorem equal_three_sharp (hn : 0 < n) (h4 : 4 ∣ n) :
    ∃ U : Frame (Fin n) 3, ortho U ∧ EqualLength U ∧ Selected false U ∧ ¬Selected true U := by
  obtain ⟨d,hd⟩ := h4
  let e : Fin n ≃ Fin 4 × Fin d := Fintype.equivOfCardEq (by simp [hd])
  exact ⟨_,cubeFrame_ortho e hn hd,cubeFrame_equal e,cubeFrame_sharp e hn⟩

theorem equal_corank_sharp (hn : n=r+3) (h4 : 4 ∣ n) :
    ∃ U : Frame (Fin n) r, ortho U ∧ EqualLength U ∧ Selected false U ∧ ¬Selected true U := by
  obtain ⟨V,hv,hl,hw,hs⟩ := equal_three_sharp (by omega) h4
  obtain ⟨U,hu,hc⟩ := completion (show n=3+r by omega) hv
  exact ⟨U,hu,hc.length (by omega) (by omega) hl,hc.symm.transfer hn (by omega) hu hw,
    fun hs' => hs (hc.transfer (by omega) (by omega) hv hs')⟩

#print axioms equal_three_sharp
#print axioms equal_corank_sharp
end RA18.Sphere
