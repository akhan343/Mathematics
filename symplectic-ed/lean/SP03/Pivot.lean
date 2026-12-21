module
public import SP03.ClearDenominators
public import SP03.Valuation

/-! Alternating congruence over a valuation subring. We only need a bounded
correction to a tangent vector, so we can eliminate ordinary matrix entries
without constructing any symplectic basis over the valuation ring. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix

variable {m : ℕ} {L : Type} [Field L]
namespace Pivot

def bounded (A : Subring L) (M : Mat m L) := ∀ i j, M i j ∈ A
variable {A : Subring L} {M N : Mat m L}

theorem bounded.mul (h : bounded A M) (k : bounded A N) : bounded A (M*N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact A.sum_mem fun r _ => A.mul_mem (h i r) (k r j)

theorem bounded.tr (h : bounded A M) : bounded A Mᵀ := fun i j => h j i

theorem std_bounded (A : Subring L) : bounded A (std m L) := by
  intro i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [std_blocks, Matrix.one_apply, apply_ite]

def eliminate (p : Idx m) (d : Idx m → L) : Mat m L :=
  1 - of fun i k => if k = p then d i else 0

theorem eliminate_mul (p : Idx m) (d : Idx m → L) (B : Mat m L) (i j : Idx m) :
    (eliminate p d * B) i j = B i j - d i * B p j := by
  rw [eliminate,sub_mul,one_mul]
  simp [Matrix.mul_apply,ite_mul]

theorem elim_bounded (p : Idx m) {d : Idx m → L} (h : ∀ i, d i ∈ A) :
    bounded A (eliminate p d) := by
  intro i j
  simp only [eliminate, Matrix.sub_apply,of_apply,Matrix.one_apply]
  apply A.sub_mem <;> split <;> simp [h]

def alt (M : Mat m L) : Mat m L := M * std m L * Mᵀ

theorem alt_skew (M : Mat m L) : (alt M)ᵀ = -alt M := by
  simp [alt, Matrix.mul_assoc]

theorem alt_mul (D M : Mat m L) : alt (D*M) = D * alt M * Dᵀ := by
  simp [alt, Matrix.mul_assoc]

theorem alt_eliminate [CharZero L] (p : Idx m) (d : Idx m → L) (M : Mat m L) (i j : Idx m) :
    alt (eliminate p d * M) i j =
      alt M i j - d i * alt M p j + d j * alt M p i := by
  let D := eliminate p d
  have sk (a b : Idx m) : alt M b a = -alt M a b := congrArg (fun Z => Z a b) (alt_skew M)
  have z : alt M p p = 0 := by
    apply add_self_eq_zero.mp
    exact eq_neg_iff_add_eq_zero.mp (sk p p)
  rw [alt_mul]
  have r (Q : Mat m L) : (Q * Dᵀ) i j = Q i j - d j * Q i p := by
    have v := eliminate_mul p d Qᵀ j i
    rw [← transpose_transpose (Q * Dᵀ), transpose_mul, transpose_transpose]
    exact v
  rw [r,eliminate_mul,eliminate_mul,z,sk p i]
  ring

/-- One integral correction recovers the row and column lost in elimination. -/
theorem restore [CharZero L] {B : Mat m L} {p r : Idx m} {t : L}
    (int : t ∈ A) (ratios : ∀ i j, t * M i j ∈ A)
    (g : bounded A (alt M)) (b : bounded A B)
    (sol : let D := eliminate p (fun i => t * M i r)
           D*M*B - (D*M*B)ᵀ = alt (D*M) + alt (D*M)) :
    ∃ W : Mat m L, bounded A W ∧ M*W - (M*W)ᵀ = alt M + alt M := by
  let d := fun i => t * M i r
  let D := eliminate p d
  let c := fun j => t * (alt M p j + alt M p j - (M*B) p j)
  have ci (j) : c j ∈ A := by
    unfold c
    rw [mul_sub,Matrix.mul_apply, Finset.mul_sum]
    refine A.sub_mem (A.mul_mem int (A.add_mem (g p j) (g p j))) (A.sum_mem ?_)
    intro i _
    rw [← mul_assoc]
    exact A.mul_mem (ratios p i) (b i j)
  let T : Mat m L := of fun i j => if i = r then c j else 0
  refine ⟨B+T,?_,?_⟩
  · intro i j
    apply A.add_mem (b i j)
    simp only [T,of_apply]
    split <;> simp [ci]
  have recov (i j : Idx m) :
      (M*(B+T)) i j = (D*M*B) i j + d i * (alt M p j + alt M p j) := by
    have ht : (M*T) i j = M i r * c j := by
      simp [T,Matrix.mul_apply,mul_ite]
    rw [mul_add,Matrix.add_apply,ht,Matrix.mul_assoc D,eliminate_mul]
    unfold c d
    ring
  ext i j
  have h : (D*M*B) i j - (D*M*B) j i = alt (D*M) i j + alt (D*M) i j :=
    congrArg (fun Z => Z i j) sol
  rw [alt_eliminate] at h
  simp only [Matrix.sub_apply,transpose_apply,recov,Matrix.add_apply]
  linear_combination h

theorem alt_correct [CharZero L] (ord : Pencil.Ordered A)
    (S : Finset (Idx m)) (M : Mat m L) (g : bounded A (alt M))
    (active : ∀ j, j ∉ S → ∀ i, M i j = 0) :
    ∃ B : Mat m L, bounded A B ∧ M*B - (M*B)ᵀ = alt M + alt M := by
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    by_cases h : bounded A M
    · refine ⟨std m L * Mᵀ,(std_bounded A).mul h.tr,?_⟩
      rw [← Matrix.mul_assoc,← show alt M = M * std m L * Mᵀ from rfl,alt_skew,sub_neg_eq_add]
    unfold bounded at h
    push Not at h
    obtain ⟨i,j,pole⟩ := h
    obtain ⟨⟨p,r⟩,big⟩ := Pencil.largest A ord
      (fun a : Idx m × Idx m => M a.1 a.2) (i,j)
    have bad : M p r ∉ A := by
      intro u
      obtain ⟨a,ha⟩ := big (i,j)
      exact pole (ha.symm ▸ A.mul_mem a.property u)
    have nz : M p r ≠ 0 := fun z => bad (z.symm ▸ A.zero_mem)
    have mem : r ∈ S := by_contra fun n => nz (active r n p)
    let t := (M p r)⁻¹
    have int : t ∈ A := (ord _).resolve_left bad
    have ratios (k l) : t * M k l ∈ A := by
      obtain ⟨a,ha⟩ := big (k,l)
      change M k l = a.val * M p r at ha
      unfold t
      rw [ha,mul_comm a.val,inv_mul_cancel_left₀ nz]
      exact a.property
    let d := fun i => t * M i r
    let D := eliminate p d
    have di : bounded A D := elim_bounded p fun i => ratios i r
    have gi : bounded A (alt (D*M)) := by
      rw [alt_mul]
      exact (di.mul g).mul di.tr
    have act : ∀ j, j ∉ S.erase r → ∀ i, (D*M) i j = 0 := by
      intro k n i
      rw [eliminate_mul]
      by_cases e : k = r
      · subst k
        unfold d
        rw [mul_comm t,mul_assoc,show t * M p r = 1 from inv_mul_cancel₀ nz,
          mul_one,sub_self]
      · have ne : k ∉ S := fun a => n (Finset.mem_erase.mpr ⟨e,a⟩)
        rw [active k ne i,active k ne p,mul_zero,sub_zero]
    obtain ⟨B,b,sol⟩ := ih _ (Finset.erase_ssubset mem) (D*M) gi act
    exact restore (p:=p) (r:=r) int ratios g b sol

end Pivot

/-- Approximate the radial vector by a tangent vector with integral error.
There is no assumption that X admits an integral block factorization. -/
theorem radial_approximation [CharZero L] {A : Subring L} (ord : Pencil.Ordered A)
    {X : Mat m L} (sp : Sp X) : ∃ H, lie H ∧ Pivot.bounded A (X-X*H) := by
  let M := Xᵀ * std m L
  have id : Pivot.alt M = std m L := by
    simp only [Pivot.alt,M,transpose_mul,transpose_transpose,std_transpose,
      ← Matrix.mul_assoc,Matrix.mul_assoc Xᵀ (std m L) (std m L),std_square,
      mul_neg,mul_one,neg_mul,neg_neg]
    exact sp
  have int : Pivot.bounded A (Pivot.alt M) := id.symm ▸ Pivot.std_bounded A
  obtain ⟨B,b,sol⟩ := Pivot.alt_correct ord Finset.univ M int (by simp)
  rw [id] at sol
  let Z := M*B - std m L
  have sy : Zᵀ = Z := by
    rw [show Z = M*B - std m L from rfl,transpose_sub,std_transpose]
    rw [show (M*B)ᵀ = M*B - (std m L + std m L) from by rw [← sol,sub_sub_cancel]]
    abel
  refine ⟨std m L * Z,lie_iff.mpr ⟨Z,sy,rfl⟩,?_⟩
  have h : X-X*(std m L * Z) = B := by
    rw [show Z = M*B - std m L from rfl,mul_sub, std_square,mul_sub,mul_neg,mul_one]
    simp only [M,← Matrix.mul_assoc,sp_reverse sp,std_square,neg_mul,one_mul]
    abel
  exact h.symm ▸ b

variable [Algebra ℚ L] {B : ℤ → AddSubgroup L} {E : Derivation ℚ L L} {e s : L}

theorem no_pole_ordered [CharZero L] (laws : OrderLaws B E e)
    {A : Subring L} (ord : Pencil.Ordered A) (base : ∀ x ∈ A, x ∈ B 0)
    (hs : s ∈ B 1) (es : E s = e*s) {X U : Mat m L} (sp : Sp X)
    (data : entries (B 0) U)
    (crit : ∀ H, lie H → pairing (s • X-U) ((s • X)*H) = 0)
    (cu : md E U = 0)
    (partialD : ∀ i j, ∃ D : Derivation ℚ L L, md D U = single i j 1 ∧
      D s = 0 ∧ ∀ k x, x ∈ B k → D x ∈ B k)
    (finite : ∃ n : ℕ, entries (B (-(n:ℤ))) (s • X)) :
    entries (B 0) (s • X) := by
  apply scaled_no_pole laws es sp data crit _ cu partialD finite
  obtain ⟨H,h,b⟩ := radial_approximation ord sp
  refine ⟨H,h,?_⟩
  rw [Matrix.smul_mul,← smul_sub]
  intro i j
  simpa using laws.product hs (base _ (b i j))

end SP03
end
