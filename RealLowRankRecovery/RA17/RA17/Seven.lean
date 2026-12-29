import RA17.Seven.Reality
import RA17.Seven.Rescale
import RA17.Seven.Count
import RA17.Seven.Projection

/-!
# Thirty-nine real linear measurements for rank two in size seven

Choose algebraically independent coefficients paired by conjugation. A
nonzero obstruction would have reversal-symmetric support. The permutation
table bounds the number of auxiliary moments needed to project its cone.
After one or two free rescalings this contradicts algebraic independence.
-/
namespace RA17.Seven

theorem symmetric {A : Mat7} (hc : ∀ i j, A i.rev j.rev = star (A i j)) :
    ∀ z : Fin 13, z.rev ∈ support A ↔ z ∈ support A := by
  have aux (z : Fin 13) (h : z ∈ support A) : z.rev ∈ support A := by
    obtain ⟨i,j,hij,rfl⟩ := mem_support.mp h
    refine mem_support.mpr ⟨i.rev,j.rev,?_,?_⟩
    · simpa [hc] using hij
    · apply Fin.ext
      simp only [idx,Fin.val_rev]
      omega
  exact fun z => ⟨fun h => by simpa using aux _ h,aux z⟩

theorem avoidance {q : Key → ℂ} {a b : ℂ}
    (hq : AlgebraicIndependent ℚ (Sum.elim q (fun x : Bool => if x then a else b)))
    (A : Mat7) (hr : A.rank ≤ 4) (hv : Valid q A)
    (hc : ∀ i j, A i.rev j.rev = star (A i j)) : A = 0 := by
  by_contra h
  obtain ⟨B,hB,hvB,hs,ha,hb⟩ := rescale A q hv h (symmetric hc) a b
    (hq.ne_zero (.inr true)) (hq.ne_zero (.inr false))
  obtain ⟨U,V,hu⟩ := table (support A) (symmetric hc)
  rw [← hs] at hu hb
  obtain ⟨S,hs',hS⟩ := projection U V B (hB.trans_le hr)
  exact contradiction_count hq hvB ha hb S (hs'.trans hu) hS

theorem mu_seven_two : mu 7 2 ≤ 39 := by
  obtain ⟨q,a,b,hs,hq⟩ := generic
  exact realize q hs (avoidance hq)

#print axioms symmetric
#print axioms avoidance
#print axioms mu_seven_two
end RA17.Seven
