module
public import SP03.BoundaryMinor

/-! Finite-step completeness tests with a single requested lower bound at infinity. -/
@[expose] public section
noncomputable section
namespace SP03.Window.Boundary
open Module Submodule Certificate MvPolynomial
variable {ι ρ K : Type} [Field K] [Fintype ι] {p : ρ → P ι K} {d N : ℕ}

theorem plateau (low : N ≤ affineDim p d) (high : affineDim p (d+1) ≤ N) :
    Module.Finite K (Alg p) ∧ finrank K (Alg p)=N := by
  have finite (k : ℕ) : Module.Finite K (imageAt p k) :=
    Module.Finite.iff_fg.mpr ((fg_words k).map _)
  have j : imageAt p d ≤ imageAt p (d+1) := Submodule.map_mono (increasing _ (Nat.le_succ _))
  have e := Submodule.eq_of_le_of_finrank_le j (high.trans low)
  have a : imageAt p d=⊤ := by
    apply top_unique
    intro y hy
    clear hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Ideal.span (Set.range p)) y
    change proj p x ∈ imageAt p d
    induction x using MvPolynomial.induction_on with
    | C c =>
      rw [← mul_one (C c),← MvPolynomial.smul_eq_C_mul,map_smul]
      exact (imageAt p d).smul_mem _ ⟨_,one_word d,rfl⟩
    | add _ _ i k => rw [map_add]; exact (imageAt p d).add_mem i k
    | mul_X y i h =>
      obtain ⟨u,b,k⟩ := h
      change proj p u = proj p y at k
      rw [e]
      refine ⟨_,times b i,?_⟩
      change proj p (X i * u)=proj p (y*X i)
      rw [map_mul,k,← map_mul,mul_comm]
  have k := finite d
  rw [a] at k
  have w := (Submodule.topEquiv (R:=K) (M:=Alg p))
  let := Module.Finite.of_surjective w.toLinearMap w.surjective
  change N ≤ finrank K (imageAt p d) at low
  change finrank K (imageAt p (d+1)) ≤ N at high
  rw [← e,a,w.finrank_eq] at high
  rw [a,w.finrank_eq] at low
  exact ⟨inferInstance,le_antisymm high low⟩

variable [DecidableEq ι]
def Step (p : ρ → P ι K) (d m n : ℕ) : Prop :=
  affineDim p d=m → ∃ (x : Fin m → Alg p),
    (∀ y ∈ imageAt p d, ∃ w : Fin m → K, ∑ j, w j • x j=y) ∧
    ∃ (r : ℕ) (v : Fin r → Option ι → Fin m → K) (i k : Fin r → Option ι),
      (Fintype.card ι+1)*m ≤ n+r ∧
      (∀ t, ∃ y : Alg p, ∀ a, ∑ j, v t a j • x j=gen p a * y) ∧
      LinearIndependent K (fun t => relation (i t) (k t) (v t))

theorem Step.upper {m n : ℕ} (s : Step p d m n) (h : affineDim p d=m) :
    affineDim p (d+1) ≤ n := by
  obtain ⟨x,a,r,v,i,k,w,l,j⟩ := s h
  have b := propagate a l j
  rw [Fintype.card_fin] at b
  exact Nat.le_of_add_le_add_right (b.trans w)

def size (N j : ℕ) := if j=6 then N-9 else if j=7 then N-1 else N

variable [Fintype ρ]
theorem criterion {j b : ℕ} (s : 6 ≤ j) (t : j ≤ 9)
    (lifted : ∀ k, 6 ≤ k → k ≤ 9 → size N k ≤ affineDim p k)
    (steps : ∀ k, j ≤ k → k < 9 → Step p k (size N k) (size N (k+1)))
    (whole : total p (j-1) ≤ size N j + b)
    (boundary : b ≤ infinity p (j-1)) :
    Module.Finite K (Alg p) ∧ finrank K (Alg p)=N := by
  have u := bound p (j-1)
  rw [Nat.sub_add_cancel (by omega)] at u
  have a : affineDim p j=size N j :=
    le_antisymm (by omega) (lifted j s t)
  have exactAt (k : ℕ) (l : j ≤ k) (r : k ≤ 9) : affineDim p k=size N k := by
    induction k, l using Nat.le_induction with
    | base => exact a
    | succ k l ih =>
      exact le_antisymm ((steps k l r).upper (ih (by omega))) (lifted _ (by omega) r)
  have w : affineDim p 9=N := by rw [exactAt 9 t le_rfl]; rfl
  exact plateau (d:=8) (lifted 8 (by decide) (by decide)) w.le
theorem mirror_eight
    (lifted : ∀ k, 6 ≤ k → k ≤ 9 → size 2544 k ≤ affineDim p k)
    (steps : ∀ k, 7 ≤ k → k < 9 → Step p k (size 2544 k) (size 2544 (k+1)))
    (whole : total p 6 ≤ 3840) (boundary : 1297 ≤ infinity p 6) :
    Module.Finite K (Alg p) ∧ finrank K (Alg p)=2544 :=
  criterion (j:=7) (b:=1297) (by decide) (by decide) lifted steps whole boundary

theorem symmetric_seven
    (lifted : ∀ k, 6 ≤ k → k ≤ 9 → size 2784 k ≤ affineDim p k)
    (steps : ∀ k, 6 ≤ k → k < 9 → Step p k (size 2784 k) (size 2784 (k+1)))
    (whole : total p 5 ≤ 4431) (boundary : 1656 ≤ infinity p 5) :
    Module.Finite K (Alg p) ∧ finrank K (Alg p)=2784 :=
  criterion (j:=6) (b:=1656) (by decide) (by decide) lifted steps whole boundary

end SP03.Window.Boundary
end
