module

public import TR31.TransferSeed
public import TR31.Packed

/-! Small exact rank tests for the four spaces of a triple in eight coordinates. -/
@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower TR31.Small
namespace Test

def d5 (A : Matrix (Fin 5) (Fin 5) ℤ) : ℤ :=
  A 0 0 * d4 (A.submatrix Fin.succ (0 : Fin 5).succAbove)
  - A 0 1 * d4 (A.submatrix Fin.succ (1 : Fin 5).succAbove)
  + A 0 2 * d4 (A.submatrix Fin.succ (2 : Fin 5).succAbove)
  - A 0 3 * d4 (A.submatrix Fin.succ (3 : Fin 5).succAbove)
  + A 0 4 * d4 (A.submatrix Fin.succ (4 : Fin 5).succAbove)

theorem d5_correct (A : Matrix (Fin 5) (Fin 5) ℤ) : d5 A = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_four]
  simp only [d5, d4_correct]
  norm_num
  ring

abbrev Raw (p : ℕ) := ℕ → Fin p → Fin 8 → ℤ
abbrev D (p : ℕ) := Matrix (Fin p) (Fin p) ℤ → ℤ

variable {p m : ℕ}

def atRow (R p i : ℕ) (a : Fin p) : Fin 8 := ⟨digit R (p*i+a.val)%8,by omega⟩

def minor (F : Raw p) (R i j : ℕ) : Matrix (Fin p) (Fin p) ℤ :=
  .of fun a b => F j a (atRow R p i b)

def agrees (F : Raw p) (R : ℕ) (A : ℕ → ℕ) (d : D p) (m : ℕ) : Bool :=
  allN (fun i => allN (fun j =>
    (d (minor F R i j) % 251).toNat == unpack A i j) m) m

theorem lower (F : Raw p) (R : ℕ) (A B : ℕ → ℕ) (d : D p)
    (hd : ∀ M, d M = M.det)
    (h : agrees F R A d m) (hi : productTest (unpack A) (unpack B) m)
    (W : Submodule ℂ (⋀[ℂ]^p (V 8)))
    (hw : ∀ j : Fin m, ιMulti ℂ p (fun a b => (F j a b : ℂ)) ∈ W) :
    m ≤ finrank ℂ W := by
  let Z := Matrix.of fun i j : Fin m => (minor F R i j).det
  let φ := Int.castRingHom (ZMod 251)
  have hm : φ.mapMatrix Z = asMat (unpack A) m := by
    ext i j
    have ht := (allN_iff _ _).mp ((allN_iff _ _).mp h i) j
    rw [beq_iff_eq,hd] at ht
    change ((minor F R i j).det : ZMod 251) = (unpack A i j : ZMod 251)
    rw [← ht,← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact (ZMod.intCast_mod _ 251).symm
  have hz : Z.det ≠ 0 := by
    have hb := test_sound hi
    rw [← hm, ← RingHom.map_det] at hb
    exact fun he => hb (he ▸ map_zero φ)
  let v := fun j : Fin m => ιMulti ℂ p (fun a b => (F j a b : ℂ))
  have hv : LinearIndependent ℂ v := by
    let g : (⋀[ℂ]^p (V 8)) →ₗ[ℂ] Fin m → ℂ :=
      LinearMap.pi fun i => alternatingMapToDual ℂ (V 8) p
        (fun b => LinearMap.proj (atRow R p i b))
    apply LinearIndependent.of_comp g
    let ψ := Int.castRingHom ℂ
    have he : g ∘ v = (ψ.mapMatrix Z).col := by
      funext j i
      change alternatingMapToDual ℂ (V 8) p (fun b => LinearMap.proj (atRow R p i b))
        (ιMulti ℂ p (fun a b => (F j a b : ℂ))) = ψ (minor F R i j).det
      rw [alternatingMapToDual_apply_ιMulti,RingHom.map_det]
      rfl
    rw [he]
    apply Matrix.linearIndependent_cols_of_det_ne_zero
    rw [← RingHom.map_det]
    change (Z.det : ℂ) ≠ 0
    exact_mod_cast hz
  have he : Submodule.span ℂ (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hw j
  simpa [finrank_span_eq_card hv] using Submodule.finrank_mono he

def slot (j : ℕ) : Fin 4 := ⟨j%4,by omega⟩
def coordinate (j : ℕ) : Fin 8 := ⟨j%8,by omega⟩
def tag (j : ℕ) : Fin 3 := ⟨j%3,by omega⟩

def rad : Raw 4 := fun j => baseInt (tag j)

def cof : Raw 3 := fun j => baseInt (tag (j/4)) ∘ (slot j).succAbove

def add (C : ℕ) : Raw 5 := fun j =>
  Fin.cons (fun b => if b = coordinate (digit C j) then 1 else 0) (baseInt (tag (j/4)))

def tan (C : ℕ) : Raw 4 := fun j =>
  Function.update (baseInt (tag (digit C (3*j)))) (slot (digit C (3*j+1)))
    (fun b => if b = coordinate (digit C (3*j+2)) then 1 else 0)

theorem rad_mem (j : ℕ) :
    ιMulti ℂ 4 (fun a b => (rad j a b : ℂ)) ∈ radial base :=
  Submodule.subset_span ⟨tag j,rfl⟩

theorem cof_mem (j : ℕ) :
    ιMulti ℂ 3 (fun a b => (cof j a b : ℂ)) ∈ cofactors base :=
  Submodule.subset_span ⟨(tag (j/4), slot j),rfl⟩

theorem add_mem (C j : ℕ) :
    ιMulti ℂ 5 (fun a b => (add C j a b : ℂ)) ∈ added base := by
  apply Submodule.subset_span
  refine ⟨(tag (j/4),fun b => (add C j 0 b : ℂ)),?_⟩
  apply congrArg (ιMulti ℂ 5)
  funext a b
  cases a using Fin.cases <;> rfl

theorem tan_mem (C j : ℕ) :
    ιMulti ℂ 4 (fun a b => (tan C j a b : ℂ)) ∈ tangent base := by
  let l := slot (digit C (3*j+1))
  apply Submodule.mem_iSup_of_mem (tag (digit C (3*j)))
  apply Submodule.subset_span
  refine ⟨(l,fun b => (tan C j l b : ℂ)),?_⟩
  apply congrArg (ιMulti ℂ 4)
  funext a b
  by_cases he : a = l
  · subst a; simp
  · unfold l at *
    simp only [Function.update_of_ne he, tan, base]

end Test
end TR31.Transfer
