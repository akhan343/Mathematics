module
public import SP03.PolarNine

/-! Certifying all projective directions by separating in one degree
and bounding the evaluation rank one degree higher. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar.Chart
open Matrix Gauge.Plane.Pole PrimeFiber Module
variable {m r n : ℕ} {K : Type} [Field K]
set_option maxHeartbeats 600000

abbrev Values (m r : ℕ) (K : Type) := Entry m → Fin r → K

def product (X : Mat m K) (v : Fin r → K) : Values m r K :=
  fun e => X e.1 e.2 • v

theorem cover (W : Fin n → Mat m K) (Q : Fin n → Fin r → K)
    (nonzero : ∀ i, W i ≠ 0)
    (L : Fin n → (Fin r → K) →ₗ[K] K)
    (dual : ∀ i j, L i (Q j)=if i=j then 1 else 0)
    (S : Submodule K (Values m r K)) (dim : finrank K S ≤ n)
    (bounds : ∀ i, product (W i) (Q i) ∈ S)
    {Z : Mat m K} {v : Fin r → K} (z : Z≠0) (u : v≠0)
    (bound : product Z v ∈ S) : ∃ i, ∃ x : K, x≠0 ∧ Z=x • W i := by
  let B := fun i => product (W i) (Q i)
  have read (a : Fin n → K) (i : Fin n) (j k : Idx m) :
      L i ((∑ h, a h • B h) (j,k))=a i*W i j k := by
    simp [Finset.sum_apply,B,product,map_sum,dual,smul_eq_mul,Finset.sum_ite_eq]
  have li : LinearIndependent K B := by
    apply Fintype.linearIndependent_iff.mpr
    intro a h i
    by_contra t
    apply nonzero i
    ext j k
    have e := read a i j k
    rw [h,Pi.zero_apply,map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left t
  have span : Submodule.span K (Set.range B) = S := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      exact bounds i
    rwa [finrank_span_eq_card li,Fintype.card_fin]
  rw [← span,Submodule.mem_span_range_iff_exists_fun] at bound
  obtain ⟨a,h⟩ := bound
  obtain ⟨i,t⟩ : ∃ i, a i≠0 := by
    by_contra! all
    have p : product Z v=0 := by rw [← h]; simp [all]
    apply z
    ext j k
    have s : Z j k • v=0 := congrFun p (j,k)
    exact (smul_eq_zero.mp s).resolve_right u
  have e (j k : Idx m) : Z j k * L i v=a i*W i j k := by
    have b := read a i j k
    rw [h] at b
    simpa only [product,map_smul,smul_eq_mul] using b
  have l : L i v≠0 := by
    intro b
    apply nonzero i
    ext j k
    have c := e j k
    rw [b,mul_zero] at c
    exact (mul_eq_zero.mp c.symm).resolve_left t
  refine ⟨i,a i/L i v,div_ne_zero t l,?_⟩
  ext j k
  rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff l]
  exact e j k

theorem Clean.scale {Y : Mat m K} (a : Clean Y) {x : K} (t : x≠0) : Clean (x • Y) := by
  constructor
  · change (x • Y.toBlocks₁₁).det≠0
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ t) a.minor
  intro Z b
  exact a.trivial _ (cancel t one_ne_zero (by rw [one_smul]; exact b))

theorem Clean.descend {F : Type} [Field F] {Y : Mat m K}
    (f : K →+* F) (a : Clean (f.mapMatrix Y)) : Clean Y := by
  refine ⟨?_,?_⟩
  · have h : f Y.toBlocks₁₁.det ≠ 0 := by rw [RingHom.map_det]; exact a.minor
    exact fun n => h (by rw [n,map_zero])
  intro A h
  exact Matrix.map_injective f.injective ((a.trivial _ (h.map f)).trans (map_zero f.mapMatrix).symm)

end SP03.Series.Polar.Chart
end
