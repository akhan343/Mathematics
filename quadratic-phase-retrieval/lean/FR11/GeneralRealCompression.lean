module

public import FR11.GeneralOddOptimal

/-!
# Lifting a family of discarded rows to larger signal dimensions

Orthonormal rows that are inexpensive to discard remain inexpensive to
discard after zero-padding the matrices. This also produces dimension
recursions for arbitrary orthonormal measurement families.
-/

@[expose] public section
noncomputable section

open Matrix


namespace FR11.RealStability



variable {d n m q : ℕ}

def Discard (B : Family ℝ d n) (loss : ℝ) : Prop :=
  ∀ H ∈ differenceCone ℝ d, energy B H ≤ loss * frob H

theorem Discard.complement {B : Family ℝ d n} {loss : ℝ}
    (h : Discard B loss) (ho : Ortho B) :
    ∃ A : Family ℝ d (ambient d-n), Ortho A ∧ Stable A (1-loss) := by
  obtain ⟨A,ha,he⟩ := ho.complement
  refine ⟨A,ha,fun H hH => ?_⟩
  linarith [he H (differenceCone_hermitian hH),h H hH]

/-- Embed the first q coordinate vectors into d dimensions. -/
def embedding (h : q ≤ d) : Matrix (Fin d) (Fin q) ℝ :=
  Matrix.of fun i j => if i = j.castLE h then 1 else 0

theorem embedding_isometry (h : q ≤ d) : (embedding h)ᴴ * embedding h = 1 := by
  ext i j
  simp [Matrix.mul_apply,embedding,eq_comm,Matrix.one_apply,Function.swap]

def expand (h : q ≤ d) (B : Mat q) : Mat d := embedding h * B * (embedding h)ᴴ

def compress (h : q ≤ d) (H : Mat d) : Mat q := (embedding h)ᴴ * H * embedding h

theorem compress_expand (h : q ≤ d) (B : Mat q) : compress h (expand h B) = B := by
  rw [compress,expand,← Matrix.mul_assoc,← Matrix.mul_assoc,embedding_isometry,Matrix.one_mul,Matrix.mul_assoc,
    embedding_isometry,Matrix.mul_one]

theorem expand_hermitian (h : q ≤ d) {B : Mat q} (hb : B.IsHermitian) :
    (expand h B).IsHermitian := by
  rw [IsHermitian,expand,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    hb.eq,Matrix.mul_assoc]

theorem compress_hermitian (h : q ≤ d) {H : Mat d} (hh : H.IsHermitian) :
    (compress h H).IsHermitian := by
  rw [IsHermitian,compress,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    hh.eq,Matrix.mul_assoc]

theorem trace_expand (h : q ≤ d) (B : Mat q) (H : Mat d) :
    trace (expand h B * H) = trace (B * compress h H) := by
  rw [expand,compress,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (embedding h),
    Matrix.mul_assoc,Matrix.mul_assoc]

theorem compress_cone (h : q ≤ d) {H : Mat d} (he : H ∈ differenceCone ℝ d) :
    compress h H ∈ differenceCone ℝ q := by
  obtain ⟨x,y,rfl⟩ := he
  refine ⟨(embedding h)ᴴ *ᵥ x,(embedding h)ᴴ *ᵥ y,?_⟩
  simp only [compress,lift,Matrix.mul_sub,Matrix.sub_mul,mul_vecMulVec,vecMulVec_mul,star_mulVec,
    conjTranspose_conjTranspose]

theorem compress_frob (h : q ≤ d) {H : Mat d} (hh : H.IsHermitian) :
    frob (compress h H) ≤ frob H := by
  let B := compress h H
  have hb : B.IsHermitian := compress_hermitian h hh
  have ha := expand_hermitian h hb
  have he := frob_nonneg (ha.sub (hh.smul (IsSelfAdjoint.all (1:ℝ))))
  have h1 : frob (expand h B) = frob B := by
    rw [frob,trace_expand,compress_expand]
    rfl
  rw [frob_sub,h1,trace_expand] at he
  change frob B ≤ _
  change 0 ≤ frob B - 2*1*frob B + 1^2*frob H at he
  linarith

theorem Ortho.expand {B : Family ℝ q n} (ho : Ortho B) (h : q ≤ d) :
    Ortho (fun i => RealStability.expand h (B i)) := by
  refine ⟨fun i => expand_hermitian h (ho.herm i),fun i j => ?_⟩
  rw [trace_expand,compress_expand,ho.gram]

theorem Discard.expand {B : Family ℝ q n} {loss : ℝ}
    (hb : Discard B loss) (h : q ≤ d) (hl : 0 ≤ loss) :
    Discard (fun i => RealStability.expand h (B i)) loss := by
  intro H he
  have ht : energy (fun i => RealStability.expand h (B i)) H = energy B (compress h H) := by
    simp only [energy,trace_expand]
  rw [ht]
  exact (hb _ (compress_cone h he)).trans
    (mul_le_mul_of_nonneg_left (compress_frob h (differenceCone_hermitian he)) hl)

theorem attainable_block (hq : 0 < q) (hqd : q ≤ d) (h2 : 2 ≤ q) :
    Attainable d (ambient d-(generatorCount q + 1)) (1/2-1/(q:ℝ)) := by
  obtain ⟨G,hg⟩ := Spin.exists_max hq
  have hr : Discard (Spin.rows G) (2/(q:ℝ)) := by
    intro H he
    rw [Spin.rows_energy,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hg.bound he) (Nat.cast_nonneg _)
  obtain ⟨A,ho,hs⟩ := (hr.expand hqd (by positivity)).complement ((hg.rows_ortho hq).expand hqd)
  refine ⟨A,ho.herm,ho.contractive,(bilinear_iff ho.herm _).mpr ?_⟩
  intro H he
  have hp : (2:ℝ) ≤ q := by exact_mod_cast h2
  have hu : 1/(q:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp
  have hh := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (trace H))
  linear_combination hs H he + hh

namespace Middle

def start (d : ℕ) := ambient d - (generatorCount (d-1) + 1)

def profile (d m : ℕ) : ℝ :=
  if m+2 < ambient d then 1/2-1/((d:ℝ)-1)
  else if m+2 = ambient d then threshold d else 1/2

theorem upper (hd : 3 ≤ d) (ho : d % 2 = 1) {g : ℝ} (hg : Attainable d m g) :
    g ≤ profile d m := by
  unfold profile
  split
  · exact upper_three hd ho (by omega) hg
  split
  · exact upper_two hd ho (by omega) hg
  · exact bilinear_half_upper (by omega) hg

theorem attain (hd : 3 ≤ d) (ho : d % 2 = 1) (hm : start d ≤ m) :
    Attainable d m (profile d m) := by
  unfold profile
  split
  · have he := attainable_block (by omega : 0 < d-1) (by omega : d-1 ≤ d) (by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at he
    exact attainable_mono he hm
  split
  · have he : m = ambient d-2 := by omega
    rw [he]
    exact attainable_two hd ho
  · exact attainable_mono (bilinear_half (by omega)) (by omega)

/-- In odd dimension the stability profile has an exceptional level at
exactly two discarded dimensions. -/
theorem profile_optimal (hd : 3 ≤ d) (ho : d % 2 = 1) (hm : start d ≤ m) :
    IsGreatest {g | Attainable d m g} (profile d m) :=
  ⟨attain hd ho hm,fun _ hg => upper hd ho hg⟩

end Middle
end FR11.RealStability
