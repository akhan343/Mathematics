module
public import RA17.Clifford.Design
import Mathlib.Tactic.FinCases

/-! Signed coordinate patterns yield literal measurement matrices by deleting
the parameter positions and taking residuals on all other entries. -/

@[expose] public section
noncomputable section
namespace RA17.Clifford
open Matrix Module
open scoped Kronecker

variable {k l d e s r : ℕ}

/-- Matrix entries are single signed parameters or zero. Each parameter has
one designated occurrence with positive sign. -/
structure Pattern (k d : ℕ) extends Design k d where
  pos : 0 < d
  pivot : Fin k → Entry d
  readback : ∀ (x : Fin k → ℝ) (i : Fin k), pencil x (pivot i).1 (pivot i).2 = x i
  signed : ∀ (x : Fin k → ℝ) (u v : Fin d), pencil x u v = 0 ∨
    ∃ i, pencil x u v = x i ∨ pencil x u v = -(x i)

namespace Pattern

variable (A : Pattern k d)

theorem pivot_injective : Function.Injective A.pivot := by
  intro i j hij
  by_contra hne
  have hi := A.readback (Pi.single i 1) i
  rw [hij,A.readback,Pi.single_eq_of_ne (Ne.symm hne),Pi.single_eq_same] at hi
  exact zero_ne_one hi

abbrev Others := {u : Entry d // u ∉ Set.range A.pivot}

theorem others_card : Fintype.card A.Others = d^2-k := by
  unfold Others; rw [Fintype.card_subtype_compl, Set.card_range_of_injective A.pivot_injective]
  simp [Entry, sq]

def read : Mat d →ₗ[ℝ] (Fin k → ℝ) where
  toFun X i := X (A.pivot i).1 (A.pivot i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def residual : Mat d →ₗ[ℝ] Mat d := LinearMap.id - A.pencil.comp A.read

def collect (f : Fin (d^2-k) ≃ A.Others) : Mat d →ₗ[ℝ] (Fin (d^2-k) → ℝ) where
  toFun X i := A.residual X (f i).val.1 (f i).val.2
  map_add' _ _ := by funext; rw [map_add]; rfl
  map_smul' _ _ := by funext; rw [map_smul]; rfl

theorem collect_ker (f : Fin (d^2-k) ≃ A.Others) :
    LinearMap.ker (A.collect f) = A.pencil.range := by
  ext X
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨A.read X, ?_⟩
    ext i j
    by_cases hu : (i,j) ∈ Set.range A.pivot
    · obtain ⟨t,ht⟩ := hu
      have hv := A.readback (A.read X) t
      change A.pencil (A.read X) _ _ = X (A.pivot t).1 (A.pivot t).2 at hv
      rw [ht] at hv
      exact hv
    · let z : A.Others := ⟨(i,j),hu⟩
      have hz := congrFun h (f.symm z)
      change A.residual X (f (f.symm z)).val.1 (f (f.symm z)).val.2 = 0 at hz
      rw [f.apply_symm_apply] at hz
      exact (sub_eq_zero.mp (show X i j - A.pencil (A.read X) i j = 0 from hz)).symm
  · rintro ⟨x,rfl⟩
    have he : A.read (A.pencil x) = x := funext (A.readback x)
    funext i
    change (A.pencil x - A.pencil (A.read (A.pencil x))) _ _ = 0
    rw [he, sub_self]
    rfl

def tests : Fin (d^2-k) → Mat d :=
  probes (A.collect (Fintype.equivFinOfCardEq A.others_card).symm)

theorem tests_kernel : LinearMap.ker (measure A.tests) = A.pencil.range := by
  rw [tests, measure_probes, A.collect_ker]

theorem tests_uniform (hr : 2*r < d) : Uniform r A.tests := by
  rw [uniform_iff_highRank hr.le, A.tests_kernel]
  exact A.toDesign.highRank A.pos (by omega)

theorem tests_signed (i : Fin (d^2-k)) (u v : Fin d) :
    A.tests i u v = 0 ∨ A.tests i u v = 1 ∨ A.tests i u v = -1 := by
  let z := (Fintype.equivFinOfCardEq A.others_card).symm i
  let X := Matrix.single u v (1:ℝ)
  have hs : ∀ a b, X a b = 0 ∨ X a b = 1 := by
    intro a b
    simp only [X, Matrix.single_apply]
    split <;> simp
  change X z.val.1 z.val.2 - A.pencil (A.read X) z.val.1 z.val.2 = 0 ∨
    X z.val.1 z.val.2 - A.pencil (A.read X) z.val.1 z.val.2 = 1 ∨
    X z.val.1 z.val.2 - A.pencil (A.read X) z.val.1 z.val.2 = -1
  by_cases hz : z.val = (u,v)
  · have hr : A.read X = 0 := by
      funext j
      have hn : A.pivot j ≠ (u,v) := fun h => z.property ⟨j,h.trans hz.symm⟩
      change X (A.pivot j).1 (A.pivot j).2 = 0
      simp only [X, Matrix.single_apply]
      split
      · rename_i h
        exact (hn (Prod.ext h.1.symm h.2.symm)).elim
      · rfl
    rw [hr,map_zero,Matrix.zero_apply,sub_zero]
    exact (hs _ _).imp_right Or.inl
  · have h0 : X z.val.1 z.val.2 = 0 := by
      simp only [X, Matrix.single_apply]
      split
      · rename_i h
        exact (hz (Prod.ext h.1.symm h.2.symm)).elim
      · rfl
    rw [h0,zero_sub]
    rcases A.signed (A.read X) z.val.1 z.val.2 with h|⟨j,h|h⟩
    · simp [h]
    · rw [h]; rcases hs (A.pivot j).1 (A.pivot j).2 with hv|hv <;>
        change A.read X j = _ at hv <;> simp [hv]
    · rw [h]; rcases hs (A.pivot j).1 (A.pivot j).2 with hv|hv <;>
        change A.read X j = _ at hv <;> simp [hv]


private theorem reindex_pos {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι ≃ Fin d) (B : Matrix ι ι ℝ) (i j : ι) :
    reindexAlgEquiv ℝ ℝ f B (f i) (f j) = B i j := by
  simp [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]

private theorem one_mul_position {t : ℝ} {x : Fin k → ℝ} {u v : Fin d}
    (ht : t = 0 ∨ ∃ i, t = x i ∨ t = -(x i)) :
    t * (1 : Mat d) u v = 0 ∨
      ∃ i, t * (1 : Mat d) u v = x i ∨ t * (1 : Mat d) u v = -(x i) := by
  by_cases h : u = v
  · simpa [Matrix.one_apply,h] using ht
  · simp [h]

def inflate (s : ℕ) (hs : 0 < s) : Pattern k (d*s) where
  toDesign := A.toDesign.inflate s
  pos := Nat.mul_pos A.pos hs
  pivot i := (finProdFinEquiv ((A.pivot i).1, (⟨0,hs⟩ : Fin s)),
    finProdFinEquiv ((A.pivot i).2, (⟨0,hs⟩ : Fin s)))
  readback x i := by
    change reindexAlgEquiv ℝ ℝ finProdFinEquiv (A.pencil x ⊗ₖ (1 : Mat s)) _ _ = _
    rw [reindex_pos, Matrix.kroneckerMap_apply]
    simp [A.readback]
  signed x u v := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨p,q⟩,rfl⟩ := finProdFinEquiv.surjective v
    simp only [Design.inflate, LinearMap.coe_mk, AddHom.coe_mk, reindex_pos,
      Matrix.kroneckerMap_apply]
    exact one_mul_position (u := j) (v := q) (A.signed x i p)

variable (B : Pattern l e)

def join : Pattern (k+l) (d*e+d*e) where
  toDesign := A.toDesign.join B.toDesign
  pos := Nat.add_pos_left (Nat.mul_pos A.pos B.pos) _
  pivot := Fin.addCases
    (fun i =>
      (Design.flat d e (.inl ((A.pivot i).1,⟨0,B.pos⟩)),
       Design.flat d e (.inl ((A.pivot i).2,⟨0,B.pos⟩))))
    (fun j =>
      (Design.flat d e (.inl (⟨0,A.pos⟩,(B.pivot j).1)),
       Design.flat d e (.inr (⟨0,A.pos⟩,(B.pivot j).2))))
  readback x i := by
    induction i using Fin.addCases <;>
      simp [Design.join, Design.block, Matrix.kroneckerMap_apply, A.readback, B.readback]
  signed x u v := by
    obtain ⟨w,rfl⟩ := (Design.flat d e).surjective u
    obtain ⟨z,rfl⟩ := (Design.flat d e).surjective v
    have hp (i j : Fin d) :
        A.pencil (x ∘ Fin.castAdd l) i j = 0 ∨ ∃ t,
        A.pencil (x ∘ Fin.castAdd l) i j = x t ∨ A.pencil (x ∘ Fin.castAdd l) i j = -(x t) := by
      rcases A.signed (x ∘ Fin.castAdd l) i j with h | ⟨t,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨Fin.castAdd l t,h⟩
    have hq (i j : Fin e) :
        B.pencil (x ∘ Fin.natAdd k) i j = 0 ∨ ∃ t,
        B.pencil (x ∘ Fin.natAdd k) i j = x t ∨ B.pencil (x ∘ Fin.natAdd k) i j = -(x t) := by
      rcases B.signed (x ∘ Fin.natAdd k) i j with h | ⟨t,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨Fin.natAdd k t,h⟩
    rcases w with ⟨i,j⟩|⟨i,j⟩ <;> rcases z with ⟨p,q⟩|⟨p,q⟩ <;>
      simp only [Design.join, LinearMap.coe_mk, AddHom.coe_mk, reindex_pos, Design.block,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    · exact one_mul_position (u:=j) (v:=q) (hp i p)
    · rw [mul_comm]
      exact one_mul_position (u:=i) (v:=p) (hq j q)
    · rw [mul_comm]
      rcases one_mul_position (u:=i) (v:=p) (hq q j) with h|⟨t,h|h⟩
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨t,Or.inr (by rw [h])⟩
      · exact Or.inr ⟨t,Or.inl (by rw [h,neg_neg])⟩
    · exact one_mul_position (u:=j) (v:=q) (hp p i)


def realPattern : Pattern 1 1 where
  toDesign := realSeed
  pos := by decide
  pivot i := (i,0)
  readback x i := by fin_cases i; simp [realSeed]
  signed x i j := by fin_cases i; fin_cases j; exact Or.inr ⟨0,Or.inl (by simp [realSeed])⟩

def complexPattern : Pattern 2 2 := realPattern.join realPattern

def quaternionPattern : Pattern 4 4 where
  toDesign := quaternionSeed
  pos := by decide
  pivot i := (i,0)
  readback x i := by fin_cases i <;> rfl
  signed x i j := by
    fin_cases i <;> fin_cases j <;>
      simp [quaternionSeed, evaluate, quaternionTable] <;>
      first | exact Or.inr ⟨_,Or.inl rfl⟩ | exact Or.inr ⟨_,Or.inr rfl⟩

set_option maxHeartbeats 2000000 in
def octonionPattern : Pattern 8 8 where
  toDesign := octonionSeed
  pos := by decide
  pivot i := (i,0)
  readback x i := by fin_cases i <;> rfl
  signed x i j := by
    fin_cases i <;> fin_cases j <;>
      simp [octonionSeed, evaluate, octonionTable] <;>
      first | exact Or.inr ⟨_,Or.inl rfl⟩ | exact Or.inr ⟨_,Or.inr rfl⟩

end Pattern

#print axioms Pattern.tests_kernel
#print axioms Pattern.tests_uniform
#print axioms Pattern.tests_signed
#print axioms Pattern.inflate
#print axioms Pattern.join
#print axioms Pattern.octonionPattern

end RA17.Clifford
