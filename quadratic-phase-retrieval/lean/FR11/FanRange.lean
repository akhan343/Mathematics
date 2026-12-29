module
public import FR11.FanRank

/-!
# Output lines and stability of rectangular compressions

At the critical count every output vector is attained on every
admissible pair of nested subspaces. This forces a lower bound on
the compressed operator norm of every combination of the rows.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Module Matrix
variable {d m r : ℕ}

theorem output_hits {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    {U V : Submodule ℝ (Vec d)} (hs : U ≤ V)
    (hu : r+1 ≤ finrank ℝ U) (hv : r+2 ≤ finrank ℝ V)
    {W : Submodule ℝ (Vec m)} (hw : m < 2*r+2+finrank ℝ W)
    (e : ℕ) (hr : r = 2^(e+1)) :
    ∃ x ∈ V, ∃ y ∈ U, outputs A x y ∈ W ∧ outputs A x y ≠ 0 := by
  obtain ⟨f,hf,h₁,h₂⟩ := nested hs hu hv
  let k := finrank ℝ (Vec m ⧸ W)
  have hdim : finrank ℝ (Vec m ⧸ W) ≤ finrank ℝ (Vec k) := by simp [Vec,k]
  obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let g := j.comp W.mkQ
  have hg (z : Vec m) (hz : g z = 0) : z ∈ W := by
    rw [← W.ker_mkQ,LinearMap.mem_ker]
    exact hj (hz.trans (map_zero j).symm)
  let B := fromFamily A hA h
  by_contra! hn
  let F : Rectangle (r+2) r k :=
    { F := fun p => g (B.F (f p.1,f p.2))
      cont := g.continuous_of_finiteDimensional.comp (B.cont.comp
        ((f.continuous_of_finiteDimensional.comp continuous_fst).prodMk
          (f.continuous_of_finiteDimensional.comp continuous_snd)))
      swap := fun x y => by rw [B.swap]
      neg := fun x y => by rw [map_neg,B.neg,map_neg]
      regular := fun x y hx hy hy' hz =>
        B.regular _ _ (fun a => hx (hf (a.trans (map_zero f).symm)))
          (fun a => hy (hf (a.trans (map_zero f).symm)))
          (hn _ (h₁ x) _ (h₂ _ hy') (hg _ hz)) }
  have hlow : 2*r+2 ≤ k := F.lower e hr (by omega)
  have hdim' : k + finrank ℝ W = m := W.finrank_quotient_add_finrank.trans (by simp [Vec])
  omega

theorem rectangle_onto {A : Family ℝ d (2*r+2)} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    {U V : Submodule ℝ (Vec d)} (hs : U ≤ V)
    (hu : r+1 ≤ finrank ℝ U) (hv : r+2 ≤ finrank ℝ V)
    (e : ℕ) (hr : r = 2^(e+1)) (z : Vec (2*r+2)) :
    ∃ x ∈ V, ∃ y ∈ U, outputs A x y = z := by
  by_cases hz : z = 0
  · exact ⟨0,V.zero_mem,0,U.zero_mem,by funext j; simp [outputs,hz]⟩
  obtain ⟨x,hx,y,hy,hw,hn⟩ := output_hits hA h hs hu hv
    (W := ℝ ∙ z) (by rw [finrank_span_singleton hz]; omega) e hr
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hw
  have ha' : a ≠ 0 := by intro he; exact hn (by rw [← ha,he,zero_smul])
  refine ⟨a⁻¹ • x,V.smul_mem _ hx,y,hy,?_⟩
  have he : outputs A (a⁻¹ • x) y = a⁻¹ • outputs A x y :=
    funext fun _ => smul_dotProduct _ _ _
  rw [he,← ha,inv_smul_smul₀ ha']

theorem compression_lower {A : Family ℝ d (2*r+2)} (hA : ∀ j, (A j).IsHermitian)
    (h : Retrieves A) {c : ℝ}
    (hc : ∀ x y, c * (x ⬝ᵥ x) * (y ⬝ᵥ y) ≤ outputs A x y ⬝ᵥ outputs A x y)
    {U V : Submodule ℝ (Vec d)} (hs : U ≤ V)
    (hu : r+1 ≤ finrank ℝ U) (hv : r+2 ≤ finrank ℝ V)
    (e : ℕ) (hr : r = 2^(e+1)) (z : Vec (2*r+2)) (hz : z ⬝ᵥ z = 1) :
    ∃ x ∈ V, ∃ y ∈ U, x ≠ 0 ∧ y ≠ 0 ∧
      c * (x ⬝ᵥ x) * (y ⬝ᵥ y) ≤ (z ⬝ᵥ outputs A x y)^2 := by
  obtain ⟨x,hx,y,hy,he⟩ := rectangle_onto hA h hs hu hv e hr z
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  refine ⟨x,hx,y,hy,?_,?_,?_⟩
  · rintro rfl; exact hn (by rw [← he]; funext j; simp [outputs])
  · rintro rfl; exact hn (by rw [← he]; funext j; simp [outputs])
  · exact (hc x y).trans_eq (by rw [he,hz,one_pow])

#print axioms output_hits
#print axioms rectangle_onto
#print axioms compression_lower

end FR11.Fan
