module
public import Mathlib
@[expose] public section

/-! Linear independence of eight constraints on a symmetric six by six
matrix. Work in coordinates given by six independent contact probes.
The only special feature of six is the count of degrees of freedom left. -/

namespace RA18.Seven
noncomputable section
open Matrix
variable {ι : Type} [DecidableEq ι]

/-- A coordinate column with at least three nonzero entries. -/
def Wide (u : ι → ℝ) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ u i ≠ 0 ∧ u j ≠ 0 ∧ u k ≠ 0

/-- No scalar multiple of the second vector is the first. -/
def Apart (u v : ι → ℝ) : Prop := ∀ c : ℝ, u ≠ c • v

theorem offdiag {u v : ι → ℝ} (hu : Wide u) (hv : Wide v) (hn : Apart u v)
    (a b : ℝ) (h : ∀ i j, i ≠ j → a * u i * u j + b * v i * v j = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨i,j,k,ij,ik,jk,ui,uj,uk⟩ := hu
  by_cases ha : a = 0
  · obtain ⟨p,q,_,pq,_,_,vp,vq,_⟩ := hv
    have hz := h p q pq
    rw [ha,zero_mul,zero_mul,zero_add] at hz
    exact ⟨ha,(mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right vq)).resolve_right vp⟩
  let c := -(b * v i) / (a * u i)
  let d := -(b * v j) / (a * u j)
  have eq (l) (hl : i ≠ l) : u l = c * v l := by
    unfold c
    rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero ha ui),neg_mul]
    linarith only [h i l hl]
  have eq' (l) (hl : j ≠ l) : u l = d * v l := by
    unfold d
    rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero ha uj),neg_mul]
    linarith only [h j l hl]
  have vk : v k ≠ 0 := fun z => uk (by rw [eq k ik,z,mul_zero])
  have ed : c = d := mul_right_cancel₀ vk ((eq k ik).symm.trans (eq' k jk))
  apply False.elim
  apply hn c
  funext l
  change u l = c * v l
  by_cases il : i = l
  · subst l
    rw [ed]
    exact eq' _ ij.symm
  exact eq l il

/-- The six basis equations become a diagonal matrix.
The two additional equations have distinct non-collinear probes. -/
theorem distinct {u v : ι → ℝ} (hu : Wide u) (hv : Wide v) (hn : Apart u v)
    (x : ι → ℝ) (a b : ℝ)
    (h : diagonal x + a • vecMulVec u u + b • vecMulVec v v = 0) :
    x = 0 ∧ a = 0 ∧ b = 0 := by
  have aux := offdiag hu hv hn a b (by
    intro i j ij
    have e := congrArg (fun (M : Matrix ι ι ℝ) => M i j) h
    simpa [diagonal_apply_ne _ ij, vecMulVec, ← mul_assoc,ij] using e)
  obtain ⟨rfl,rfl⟩ := aux
  simp at h
  exact ⟨h,rfl,rfl⟩

/-- Polarized equations in the direction of a shared contact probe. -/
def cross (i : ι) (v : ι → ℝ) : Matrix ι ι ℝ :=
  vecMulVec (Pi.single i 1) v + vecMulVec v (Pi.single i 1)

theorem cross_ne {i j : ι} (h : i ≠ j) (v : ι → ℝ) :
    cross i v i j = v j := by
  simp [cross,vecMulVec,Pi.single_apply,h.symm]

theorem cross_miss {i j k : ι} (h : i ≠ j) (g : i ≠ k) (v : ι → ℝ) :
    cross i v j k = 0 := by
  simp [cross,vecMulVec,Pi.single_apply,h.symm,g.symm]

theorem repeated {u : ι → ℝ} (hu : Wide u) (i : ι) (x v : ι → ℝ) (a : ℝ)
    (h : diagonal x + a • vecMulVec u u + cross i v = 0) :
    a = 0 ∧ ∀ j, i ≠ j → v j = 0 := by
  obtain ⟨p,q,r,pq,pr,qr,up,uq,ur⟩ := hu
  have ex : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ u j ≠ 0 ∧ u k ≠ 0 := by
    by_cases ip : i = p
    · subst i; exact ⟨q,r,pq,pr,qr,uq,ur⟩
    by_cases iq : i = q
    · subst i; exact ⟨p,r,pq.symm,qr,pr,up,ur⟩
    exact ⟨p,q,ip,iq,pq,up,uq⟩
  obtain ⟨j,k,ij,ik,jk,uj,uk⟩ := ex
  have e := congrArg (fun (M : Matrix ι ι ℝ) => M j k) h
  simp [cross_miss ij ik,vecMulVec,jk,uj,uk] at e
  refine ⟨e,fun l il => ?_⟩
  have g := congrArg (fun (M : Matrix ι ι ℝ) => M i l) h
  simpa [cross_ne il,il,e] using g

/-- The extra two incidence equations for a repeated pair are independent
when their two directions are independent modulo the shared probe. -/
theorem two_more {u : ι → ℝ} (hu : Wide u) (i : ι) (v w : ι → ℝ)
    (hvw : ∀ b c : ℝ, (∀ j, i ≠ j → b * v j + c * w j = 0) → b = 0 ∧ c = 0)
    (x : ι → ℝ) (a b c : ℝ)
    (h : diagonal x + a • vecMulVec u u + b • cross i v + c • cross i w = 0) :
    x = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc : cross i (b • v + c • w) = b • cross i v + c • cross i w := by
    ext k l
    simp [cross,vecMulVec]
    ring
  rw [add_assoc _ (b • _),← hc] at h
  obtain ⟨rfl,g⟩ := repeated hu i x (b • v + c • w) a h
  obtain ⟨rfl,rfl⟩ := hvw b c g
  refine ⟨?_,rfl,rfl,rfl⟩
  ext j
  have e := congrArg (fun (M : Matrix ι ι ℝ) => M j j) h
  simpa [cross,vecMulVec] using e

end
end RA18.Seven
