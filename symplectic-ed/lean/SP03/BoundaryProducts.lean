module
public import SP03.BoundaryClosure

/-! Estimate the next filtered image by commutation on arbitrary lifted products.
An index of type Option ι represents a generator, including the unit at none. -/
@[expose] public section
noncomputable section
namespace SP03.Window.Boundary
open Module Submodule Certificate MvPolynomial
variable {ι ρ K J : Type} [Field K] [Fintype ι] [Fintype J] {p : ρ → P ι K} {d r : ℕ}

def gen (p : ρ → P ι K) : Option ι → Alg p
  | none => 1
  | some i => proj p (X i)

def imageAt (p : ρ → P ι K) (d : ℕ) := (words ι K d).map (proj p).toLinearMap

def evaluate (x : J → Alg p) : (Option ι → J → K) →ₗ[K] Alg p where
  toFun u := ∑ i, ∑ j, u i j • (gen p i * x j)
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,
    Finset.smul_sum]

variable [DecidableEq ι]

def slot (i : Option ι) (v : J → K) (k : Option ι) := if k=i then v else 0

theorem at_slot (x : J → Alg p) (i : Option ι) (v : J → K) :
    evaluate x (slot i v)=gen p i * ∑ j, v j • x j := by
  change (∑ k, ∑ j, slot i v k j • (gen p k * x j))=_
  rw [Finset.sum_eq_single i]
  · simp [slot,Finset.mul_sum,mul_smul_comm]
  · intro k _ n; simp [slot,n]
  simp

theorem covers {x : J → Alg p} (h : ∀ y ∈ imageAt p d, ∃ v : J → K, ∑ j, v j • x j=y) :
    imageAt p (d+1) ≤ (evaluate x).range := by
  let R := (evaluate x).range.comap (proj p).toLinearMap
  have a (y : P ι K) (b : y ∈ words ι K d) (i : Option ι) :
      gen p i * proj p y ∈ (evaluate x).range := by
    obtain ⟨v,t⟩ := h (proj p y) ⟨y,b,rfl⟩
    exact ⟨slot i v,by rw [at_slot,t]⟩
  apply Submodule.map_le_iff_le_comap.mpr
  change grow (words ι K d) ≤ R
  apply grow_le
  · intro y b
    change proj p y ∈ (evaluate x).range
    simpa only [gen,one_mul] using a y b none
  intro i y b
  change proj p (X i*y) ∈ (evaluate x).range
  rw [map_mul]; exact a y b (some i)

def relation (i k : Option ι) (v : Option ι → J → K) := slot i (v k) - slot k (v i)

theorem commutes (x : J → Alg p) {y : Alg p} {v : Option ι → J → K}
    (h : ∀ i, ∑ j, v i j • x j = gen p i * y) (i k : Option ι) :
    relation i k v ∈ (evaluate x).ker := by
  rw [LinearMap.mem_ker,relation,map_sub,at_slot,at_slot,h,h,mul_left_comm,sub_self]

theorem propagate {x : J → Alg p}
    (h : ∀ y ∈ imageAt p d, ∃ v : J → K, ∑ j, v j • x j=y)
    {v : Fin r → Option ι → J → K} {i k : Fin r → Option ι}
    (table : ∀ t, ∃ y : Alg p, ∀ a, ∑ j, v t a j • x j=gen p a * y)
    (ind : LinearIndependent K (fun t => relation (i t) (k t) (v t))) :
    affineDim p (d+1) + r ≤ (Fintype.card ι+1)*Fintype.card J := by
  let L := evaluate x
  have z (t : Fin r) : relation (i t) (k t) (v t) ∈ L.ker := by
    obtain ⟨y,w⟩ := table t
    exact commutes _ w _ _
  let f : Fin r → L.ker := fun t => ⟨_,z t⟩
  have li : LinearIndependent K f := LinearIndependent.of_comp L.ker.subtype ind
  have j := li.fintype_card_le_finrank
  rw [Fintype.card_fin] at j
  have b := L.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_option,
    finrank_pi] at b
  exact (Nat.add_le_add (Submodule.finrank_mono (covers h)) j).trans b.le
end SP03.Window.Boundary
end
