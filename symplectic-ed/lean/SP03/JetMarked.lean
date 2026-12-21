module
public import SP03.JetMarkPerm
public import SP03.JetThirdActionSolve
public import SP03.JetThirdActionCount

/-! Three marked point lifts with no residual velocity hypotheses. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetMark
open Matrix JetFrame
set_option maxHeartbeats 3500000

open DiagPhase DiagPhase.FlowPole JetSpot
variable {d : Idx 4 → ℂ}

theorem marked_pole (a : AlgebraicIndependent ℚ d) (k : Fin 3) :
    FixedExample d (.inl k) := by
  let g := perm k
  have b := a.comp (Matching.both g) (Matching.both g).injective
  obtain ⟨i,m,t,hp,hg⟩ := mark_units b
  obtain ⟨e,hs⟩ := mark_zero (d ∘ Matching.both g)
  obtain ⟨L,R,f,s,w,l,hq,hR⟩ := to_frame b (by norm_num) i
  have c : rows g L * DiagPole.lead ℂ * (rows g R)ᵀ = factor k • standard d (.inl k) := by
    rw [rows_mul,rows_pair,l,permuted]
  obtain ⟨V,h,v⟩ := Jet.free_avoid d (fun _ : Unit => standard d (.inl k))
    (fun _ => (valid a true true (rep (.inl k))).1.nz)
  have p : pairing (rows g L * DiagPole.lead ℂ * (rows g R)ᵀ) V ≠ 0 := by
    rw [c,pairing,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
    exact mul_ne_zero (factor_ne k) (v ())
  have j := third_hit (row_frame g f) s m t (row_data d g w) hq hR e hs hp hg (h.joint a) p
  rw [c] at j
  exact ⟨V,h,j.scale (factor_ne k)⟩

#print axioms marked_pole

end SP03.Series.JetMark
end
