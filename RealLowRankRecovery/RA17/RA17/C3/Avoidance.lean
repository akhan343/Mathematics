module
public import RA17.C3.Reality
public import RA17.C3.Rescale
public import RA17.C3.Count
public import RA17.C3.Projection
public import RA17.C3.Totals

/-! The projection criterion for ten free dimensions. -/
@[expose] public section
namespace RA17.C3
variable {D : ℕ}

theorem symmetric {A : Bands.CMat D} (hc : ∀ i j, A i.rev j.rev = star (A i j)) :
    ∀ z : Z D, z.rev ∈ support A ↔ z ∈ support A := by
  have aux (z : Z D) (h : z ∈ support A) : z.rev ∈ support A := by
    obtain ⟨i,j,hij,rfl⟩ := mem_support.mp h
    refine mem_support.mpr ⟨i.rev,j.rev,?_,?_⟩
    · simpa [hc] using hij
    · apply Fin.ext
      simp only [idx,Fin.val_rev]
      omega
  exact fun z => ⟨fun h => by simpa using aux _ h,aux z⟩

def Criterion (D : ℕ) : Prop :=
  ∀ T : Finset (Z D), (∀ z, z.rev ∈ T ↔ z ∈ T) →
    ∃ U V : Perm D, (∑ z ∈ T, gain (off z)) ≤ (∑ z, ((band U V T z).card - (D-2))) +
      if T ⊆ {middle D} then 0 else 1

theorem avoidance (hd : 7 ≤ D+1) (hcrit : Criterion D)
    {q : Key D → ℂ} {a b : ℂ}
    (hq : AlgebraicIndependent ℚ (Sum.elim q (fun x : Bool => if x then a else b)))
    (A : Bands.CMat D) (hr : A.rank ≤ D-2) (hv : Valid q A)
    (hc : ∀ i j, A i.rev j.rev = star (A i j)) : A = 0 := by
  by_contra h
  obtain ⟨B,hB,hvB,hs,ha,hb⟩ := rescale A q hv h (symmetric hc) a b
    (hq.ne_zero (.inr true)) (hq.ne_zero (.inr false))
  obtain ⟨U,V,hg⟩ := hcrit (support A) (symmetric hc)
  have hu := cost_of_savings hd hg
  rw [← hs] at hu hb
  obtain ⟨S,hs',hS⟩ := projection U V B (hB.trans_le hr)
  exact contradiction_count hq hvB ha hb S (hs'.trans hu) hS

theorem gain_of_criterion (r : ℕ) (hr : 2*r = D-2) (hd : 7 ≤ D+1) (hcrit : Criterion D) :
    mu (D+1) r ≤ (D+1)^2 - 10 := by
  obtain ⟨q,a,b,hs,hq⟩ := generic D
  rw [← total_need D hd]
  exact realize r hr q hs (avoidance hd hcrit hq)

#print axioms avoidance
#print axioms gain_of_criterion
end RA17.C3
