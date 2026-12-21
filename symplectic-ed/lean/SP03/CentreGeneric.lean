module
public import SP03.CentreFunctions

/-! A single point over independent data detects all polynomial
relations on the central locus of its rank. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U V Y Z : ComplexMat m} {P Q : ℂ → ComplexMat m}
  {φ : DataField m →+* ℂ} {p : Probe m}

def hit (U Y : ComplexMat m) (P Q : ℂ → ComplexMat m) : Set ℂ :=
  {t | ∃ f : ℂ ≃+* ℂ, (∀ i, f (flat U i)=flat (P t) i) ∧ f.mapMatrix Y=Q t}

theorem finite_hit (a : AlgebraicIndependent ℚ (flat U)) (g : ∀ i, φ (dataVar m i)=flat U i)
    (b : central U Y) (n : readAt φ Y p ≠ 0)
    (u : PolyMat P) (z : PolyMat Q) (k : P 0=U) (e : readAt φ (Q 0) p=0) :
    (hit U Y P Q).Finite := by
  obtain ⟨w,o,s⟩ := nonzero_minpoly φ a g b p n
  obtain ⟨A,_,pol,_,h⟩ := read_polynomial p u z w
  dsimp only at h
  have l : A 0 ≠ 0 := by
    obtain ⟨x,r⟩ := h 0 φ (by simpa only [k] using g)
    rw [← r,e]
    exact mul_ne_zero o x
  apply (pol.finite_zero l).subset
  intro t ht
  obtain ⟨f,d,r⟩ := ht
  obtain ⟨_,v⟩ := h t (f.toRingHom.comp φ) (fun i => by
    rw [RingHom.comp_apply,g]; exact d i)
  change A t=0
  rw [← v,← r,read_conj,← Polynomial.map_map]
  have w₁ := Polynomial.eval_map_apply (p:=w.map φ) f.toRingHom (readAt φ Y p)
  rw [s,map_zero] at w₁
  exact mul_eq_zero_of_left w₁ _

theorem probe_vanishes (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, φ (dataVar m i)=flat U i) (c : central U Z) (e : readAt φ Z p=0)
    (b : central V Y) (l : Z.rank=Y.rank)
    (ψ : DataField m →+* ℂ) (k : ∀ i, ψ (dataVar m i)=flat V i) :
    readAt ψ Y p=0 := by
  classical
  by_contra n
  obtain ⟨P,Q,u,z,g₀,g₁,z₀,z₁,w⟩ := centre_path c b l
  obtain ⟨A,_,pol,_,h⟩ := read_curve p u z
  dsimp only at h
  have r : A 1 ≠ 0 := by
    obtain ⟨x,y⟩ := h 1 ψ (by simpa only [g₁] using k)
    rw [← y,z₁]
    exact mul_ne_zero n x
  let I := {x : Centre U Z.rank // readAt φ x.val p ≠ 0}
  let := finite_centre a Z.rank
  have fin : (⋃ i : I, hit U i.val.val P Q).Finite :=
    Set.finite_iUnion fun i => finite_hit a g i.val.property.1 i.property u z g₀ (by rwa [z₀])
  have ip : ∀ i, PolyFn fun t => flat (P t) i := fun i => u i.1 i.2
  apply independent_infinite ip (by rwa [g₀])
  apply ((pol.finite_zero r).union fin).subset
  intro t ht
  obtain ⟨f,d⟩ := conjugate a ht
  obtain ⟨W,b',e',j⟩ := move_back (V:=P t) f d (w t).1
  by_cases o : readAt φ W p=0
  · left
    obtain ⟨_,v⟩ := h t (f.toRingHom.comp φ) (fun i => by
      rw [RingHom.comp_apply,g]; exact d i)
    change A t=0
    rw [← v,← j,read_conj,o,map_zero,zero_mul]
  · right
    exact Set.mem_iUnion.mpr ⟨⟨⟨W,b',e'.trans (w t).2⟩,o⟩,f,d,j⟩

theorem common_kernel (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, φ (dataVar m i)=flat U i) (c : central U Z) (b : central U Y)
    (l : Z.rank=Y.rank) :
    RingHom.ker (readAt φ Z) = RingHom.ker (readAt φ Y) := by
  ext p
  exact ⟨fun h => probe_vanishes a g c h b l φ g, fun h => probe_vanishes a g b h c l.symm φ g⟩

end SP03.Series
end
