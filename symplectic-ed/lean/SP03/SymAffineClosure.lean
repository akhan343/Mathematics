module
public import SP03.SymCompressCubic
public import SP03.SymRankClosure
public import SP03.SymAffineProduct

/-! Convert the two selected batches of raw multiplication rows into
the nine additional generators used by the one-variable closure argument.
The first 211 correction rows cancel x. The last nine land in the span
of the first 211 y-products modulo the lower degree. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine
open Matrix Module SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 1600000

variable {K A I J H : Type} [Field K] [CommRing A] [Algebra K A]
variable [Fintype J] [Fintype H]

def applyRow (B : Matrix I J K) (v : J → A) (i : I) := ∑ j, B i j • v j

theorem row_mem (U : Submodule K A) (B : Matrix I J K) (v : J → A)
    (h : ∀ j, v j ∈ U) (i : I) : applyRow B v i ∈ U :=
  U.sum_mem fun j _ => U.smul_mem _ (h j)

theorem row_mul (B : Matrix I J K) (C : Matrix J H K) (v : H → A) (i : I) :
    applyRow B (applyRow C v) i = applyRow (B*C) v i := by
  simp only [applyRow,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,Matrix.mul_apply]

theorem transfer_row (U : Submodule K A) (B : Matrix I J K)
    {x : A} {v : J → A} {C : Matrix J H K} {p : H → A}
    (r : ∀ i, x * v i - applyRow C p i ∈ U) (i : I) :
    x * applyRow B v i - applyRow (B*C) p i ∈ U := by
  have t := row_mem U B (fun j => x * v j - applyRow C p j) r i
  rw [← row_mul]
  simpa only [applyRow,smul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_smul_comm] using t

omit [Fintype J] in
theorem eq_row {B : Matrix I H K} {C : Matrix J H K} {i : I} {j : J}
    (p : H → A) (h : ∀ k, B i k = C j k) :
    applyRow B p i = applyRow C p j := by simp only [applyRow,h]

omit [Fintype J] in
theorem add_row {B : Matrix I H K} {C : Matrix J H K} {D : Matrix I H K}
    {i : I} {j : J} (p : H → A) (h : ∀ k, B i k + D i k = C j k) :
    applyRow B p i + applyRow D p i = applyRow C p j := by
  simp only [applyRow,← Finset.sum_add_distrib,← add_smul,h]

variable {m n : ℕ}
variable {U : Submodule K A} {x y : A} {g : I → A}

structure Raw (U : Submodule K A) (x y : A) (p u : Fin (m+n) → A) (v : Fin m → A)
    (X Y : Matrix (Fin (m+n)) (Fin (m+n)) K) (V W : Matrix (Fin m) (Fin (m+n)) K) : Prop where
  u_mem : ∀ i, u i ∈ U
  v_mem : ∀ i, v i ∈ U
  xu : ∀ i, x * u i - applyRow X p i ∈ U
  yu : ∀ i, y * u i - applyRow Y p i ∈ U
  xv : ∀ i, x * v i - applyRow V p i ∈ U
  yv : ∀ i, y * v i - applyRow W p i ∈ U

/-- The raw tables need only be valid modulo the lower degree. -/
def close {p u : Fin (m+n) → A} {b : Fin m → A}
    {X Y R N : Matrix (Fin (m+n)) (Fin (m+n)) K}
    {V W : Matrix (Fin m) (Fin (m+n)) K}
    (r : Raw U x y p u b X Y V W) (cover : step g U ≤ U ⊔ listSpan K p)
    (i₀ i₁ : I) (x₀ : g i₀ = x) (y₁ : g i₁ = y) (s : Fin n → Fin m)
    (rx : ∀ i j, (R * X) (Fin.castAdd n i) j = V i j)
    (ry : ∀ i j, (R * Y) (Fin.castAdd n i) j + N (Fin.castAdd n i) j = W i j)
    (rt : ∀ i j, (R * X) (Fin.natAdd m i) j = N (Fin.castAdd n (s i)) j)
    (rz : ∀ i j, (R * Y) (Fin.natAdd m i) j = N (Fin.natAdd m i) j) :
    ClosingRows (m:=m) (n:=n) U g x y X N := by
  let v (i : Fin m) := b i - applyRow R u (Fin.castAdd n i)
  let t (i : Fin n) := applyRow R u (Fin.natAdd m i)
  have f (i : Fin m) : x * v i ∈ U := by
    have e := transfer_row U R r.xu (Fin.castAdd n i)
    rw [eq_row p (rx i)] at e
    simpa only [v,mul_sub,sub_sub_sub_cancel_right] using U.sub_mem (r.xv i) e
  have l (i : Fin m) : y * v i - applyRow N p (Fin.castAdd n i) ∈ U := by
    have e := transfer_row U R r.yu (Fin.castAdd n i)
    have a := r.yv i
    rw [← add_row p (ry i)] at a
    convert U.sub_mem a e using 1
    unfold v
    rw [mul_sub]
    abel
  have w (i : Fin n) : x * t i ∈ U ⊔ listSpan K (fun j => y * v j) := by
    have a := transfer_row U R r.xu (Fin.natAdd m i)
    rw [eq_row p (rt i)] at a
    have d : x * t i - y * v (s i) ∈ U := by
      simpa only [sub_sub_sub_cancel_right] using U.sub_mem a (l (s i))
    exact Submodule.mem_sup.mpr ⟨_,d,_,in_list K (fun j => y * v j) (s i),sub_add_cancel _ _⟩
  refine ⟨p,u,v,t,cover,?_,?_,r.u_mem,?_,?_,f,w,r.xu,?_⟩
  · intro a h
    rw [← x₀]
    exact cover (step_times h i₀)
  · intro a h
    rw [← y₁]
    exact cover (step_times h i₁)
  · intro i
    exact U.sub_mem (r.v_mem i) (row_mem U R u r.u_mem _)
  · intro i
    exact row_mem U R u r.u_mem _
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact l j
    · rw [Fin.append_right]
      have e := transfer_row U R r.yu (Fin.natAdd m j)
      rw [eq_row p (rz j)] at e
      exact e

#print axioms close
end SP03.SymAffine
end
