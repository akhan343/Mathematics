module
public import SP03.OddBorder

/-! Soundness and termination of the finite, odd-only rank criterion. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open MvPolynomial Window Submodule
namespace Signs
variable {m d h : ℕ} {U : ComplexMat m} (u : Signs U)

variable {u}
theorem stable (g : u.gainAt (d+2) h=u.gainAt d (h+2)) :
    finrank ℂ u.odd = u.gainAt d (h+2) := by
  obtain ⟨B,s,e,r,f⟩ := Window.agreement (u.word_le (Nat.le_add_right d 2))
    (u.row_le (Nat.le_add_right h 2)) g
  obtain ⟨p,x,z⟩ := Window.projection (u.row_dis (s.trans inf_le_right) e)
  let t : u.Test B d h := ⟨s,r,p,x,z⟩
  let l := LinearEquiv.ofBijective (oddMap (s.trans inf_le_right))
    ⟨faithful _ t.disjoint,onto_odd s r⟩
  exact l.finrank_eq.symm.trans f

theorem exact_span {B : Spc m} (s : B ≤ u.wordSpace d)
    (v : Disjoint B (relations (equations U)))
    (e : u.minusSpace ≤ B ⊔ (u.minusSpace ⊓ relations (equations U)))
    (r : u.wordSpace d ⊓ relations (equations U) ≤ rows (equations U) h) :
    u.gainAt d h = finrank ℂ B := by
  apply Window.of_span (R:=u.rowSpace h) s (v.mono_right (inf_le_left.trans (rows_le _ _)))
  intro x k
  obtain ⟨b,t,z,w,a⟩ := Submodule.mem_sup.mp (e k.2)
  have j : z ∈ u.wordSpace d := by
    rw [eq_sub_of_add_eq' a]
    exact Submodule.sub_mem _ k (s t)
  exact Submodule.mem_sup.mpr ⟨b,t,z,⟨r ⟨j,w.2⟩,w.1⟩,a⟩

theorem terminates (u : Signs U) [Module.Finite ℂ (AlgebraAt U)] :
    ∃ d₀, ∀ d ≥ d₀, ∃ h₀, ∀ h ≥ h₀, u.gainAt (d+2) h=u.gainAt d (h+2) := by
  obtain ⟨B,q,v,e⟩ := Window.piece u.minusSpace (relations (equations U))
  let f := oddMap q
  have t : Function.Injective f := faithful q v
  have b : B.FG := Module.Finite.iff_fg.mp (Module.Finite.of_injective f t)
  obtain ⟨a,k⟩ := Window.truncate (f:=words (Entry m) ℂ) (increasing _) b
    (by rw [words_all]; exact le_top)
  refine ⟨a,fun d ad => ?_⟩
  have s : B ≤ u.wordSpace d := le_inf (k.trans (increasing _ ad)) q
  have w := u.word_le (Nat.le_add_right d 2)
  have fg : (u.wordSpace (d+2) ⊓ relations (equations U)).FG :=
    (Module.Finite.iff_fg.mp (u.wordFinite _)).of_le inf_le_left
  obtain ⟨l,r⟩ := Window.truncate (f:=rows (equations U)) (increasing _) fg
    (by rw [rows_all]; exact inf_le_right)
  refine ⟨l,fun h lh => ?_⟩
  have r' : u.wordSpace (d+2) ⊓ relations (equations U) ≤ rows (equations U) h :=
    r.trans (increasing _ lh)
  exact (exact_span (s.trans w) v e.ge r').trans (exact_span s v e.ge
    ((inf_le_inf w le_rfl).trans (r'.trans (increasing _ (Nat.le_add_right h 2))))).symm

theorem complete (u : Signs U) [Module.Finite ℂ (AlgebraAt U)] (n : ℕ) :
    finrank ℂ u.odd=n ↔ ∃ d h, u.gainAt (d+2) h=n ∧ u.gainAt d (h+2)=n := by
  constructor
  · intro g
    obtain ⟨d,p⟩ := u.terminates
    obtain ⟨h,b⟩ := p d le_rfl
    have z := b h le_rfl
    have w := (stable z).symm.trans g
    exact ⟨d,h,z.trans w,w⟩
  rintro ⟨d,h,x,y⟩
  exact (stable (d:=d) (h:=h) (x.trans y.symm)).trans y

end Signs

end SP03.Odd
