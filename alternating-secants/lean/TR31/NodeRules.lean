module
public import TR31.NodePair

/-! # Eight geometric splitting rules for the ordinary groups -/
@[expose] public section
noncomputable section
namespace TR31.Node
open Orbit exteriorPower
open Binary (masks)
open Transfer (V independent_frame independent_inc upFrame upFrame_li inc e inside front)
variable {p n k : ℕ}

def T (p n) := masks p n (tangent p n)
def S (p n) := masks p n (stars p n)
def B (p n) := masks p n (faces p n)
def F (p n) := masks p n [full p]
def X (p n) := masks p n (pair p n)
def Y (p n) := masks p n (copair p n)

theorem tangent_left (hp : 0<p) (hn : p+1<n) :
    Splits [T (p+1) (n+1)] [T (p+1) n] [B p n] := by
  obtain ⟨u,hu⟩ := independent_frame (show p+1 ≤ n by omega)
  exact (Splits.single (Approaches.of_le (Transfer.tangent_avoids u))).transport
    (as_tangent (independent_inc hu) (by omega) (by omega)).symm.preserve
    (as_tangent hu (by omega) hn).preserve (as_faces hu hp (by omega)).preserve

theorem tangent_right (hp : 0<p) (hn : p+1<n) :
    Splits [T (p+1) (n+1)] [S (p+1) n] [T p n] := by
  obtain ⟨u,hu⟩ := independent_frame (show p ≤ n by omega)
  exact (Splits.single (Approaches.of_le (Transfer.tangent_through u))).transport
    (as_tangent (upFrame_li hu) (by omega) (by omega)).symm.preserve
    (as_stars hu hn).preserve (as_tangent hu hp (by omega)).preserve

theorem star_left (hn : p+1<n) :
    Splits [S (p+1) (n+1)] [S (p+1) n] [F p n] := by
  obtain ⟨u,hu⟩ := independent_frame (show p ≤ n by omega)
  exact (Splits.single (Approaches.of_le (Transfer.star_avoids u))).transport
    (as_stars (independent_inc hu) (by omega)).symm.preserve
    (as_stars hu hn).preserve (as_point hu (by omega)).preserve

theorem star_right (hp : 0<p) (hn : p+1<n) :
    Splits [S (p+1) (n+1)] [] [S p n] := by
  obtain _|p := p
  · omega
  obtain ⟨u,hu⟩ := independent_frame (show p ≤ n by omega)
  have h : direct (⊥ : Space (p+2) n) (Transfer.star u) ≤ Transfer.star (upFrame u) := by
    rw [direct,Submodule.map_bot,bot_sup_eq]
    exact Transfer.star_through u
  exact (Splits.single (Approaches.of_le h)).transport
    (as_stars (upFrame_li hu) (by omega)).symm.preserve
    (Preserves.nil _) (as_stars hu (by omega)).preserve

theorem face_left (hn : p+1<n) :
    Splits [B (p+1) (n+1)] [B (p+1) n] [] := by
  obtain ⟨u,hu⟩ := independent_frame (show p+2 ≤ n by omega)
  have h : direct (Transfer.faces u) (⊥ : Space p n) ≤ Transfer.faces (inc n ∘ u) := by
    rw [direct,Submodule.map_bot,sup_bot_eq]
    exact Transfer.faces_avoids u
  exact (Splits.single (Approaches.of_le h)).transport
    (as_faces (independent_inc hu) (by omega) (by omega)).symm.preserve
    (as_faces hu (by omega) hn).preserve (Preserves.nil _)

theorem face_right (hp : 0<p) (hn : p+1<n) :
    Splits [B (p+1) (n+1)] [F (p+1) n] [B p n] := by
  obtain ⟨u,hu⟩ := independent_frame (show p+1 ≤ n by omega)
  exact (Splits.single (Approaches.of_le (Transfer.faces_through u))).transport
    (as_faces (upFrame_li hu) (by omega) (by omega)).symm.preserve
    (as_point hu hn.le).preserve (as_faces hu hp (by omega)).preserve

lemma two {U A C : Space p n} (h : Same U A) (k : Same U C) :
    Preserves [A ⊔ C] [U,U] := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨f,rfl⟩ := k
  exact Preserves.pair g f

/-- Two stars meeting along a line in the projection. Inclining the second
star frees a decomposable line in the opposite component. -/
theorem star_two (hn : k+3 ≤ n) :
    Splits [S (k+3) (n+1),S (k+3) (n+1)] [F (k+3) n] [X (k+2) n] := by
  obtain ⟨z,x,y,u,h,hY⟩ := pair_geometry hn
  have hxy := (linearIndependent_finCons.mp h).1
  have hx : LinearIndependent ℂ (Fin.cons x u) := by
    have he := hxy.comp (Fin.succ (0 : Fin (k+1))).succAbove Fin.succAbove_right_injective
    rw [Fin.cons_comp_succ_succAbove] at he
    exact he
  have hy : LinearIndependent ℂ (Transfer.tilted z (Fin.cons y u)) :=
    Transfer.independent_cons (linearIndependent_finCons.mp hxy).1 (by simp)
  let w := ιMulti ℂ (k+2) (Fin.cons x (Fin.cons y u))
  let A := Transfer.star (Fin.cons x u)
  let C := Transfer.star (Fin.cons y u)
  let M := Transfer.star (upFrame (Fin.cons x u)) ⊔
    Transfer.star (Transfer.tilted z (Fin.cons y u))
  have ha : ∀ v ∈ A, front (k+2) n v ∈ M :=
    fun _ hv => Submodule.mem_sup_left (Transfer.star_through _ (Submodule.mem_map_of_mem hv))
  have hc : ∀ v ∈ C, inside (k+3) n (Transfer.prepend (k+2) n z v) + front (k+2) n v ∈ M :=
    fun _ hv => Submodule.mem_sup_right (Transfer.tilted_lift hv z)
  have hd : Approaches (direct (Submodule.span ℂ {ιMulti ℂ (k+3) (Fin.cons z (Fin.cons x (Fin.cons y u)))}) (X (k+2) n)) M := by
    apply reverse_limit
    · have hw : w ∈ A ⊓ C := Transfer.star_shared _ _ _
      rw [Submodule.map_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem]
      simpa [w] using M.sub_mem (hc w hw.2) (ha w hw.1)
    · intro v hv
      obtain ⟨i,hi,j,hj,rfl⟩ := Submodule.mem_sup.mp (hY hv)
      refine ⟨Transfer.prepend _ _ z j,?_⟩
      rw [map_add,add_comm _ (front _ _ j),← add_assoc]
      exact M.add_mem (hc j hj) (ha i hi)
  exact (Splits.single hd).transport
    (two (as_stars (upFrame_li hx) (by omega)) (as_stars hy (by omega)))
    (as_point h hn).preserve (Preserves.refl _)

/-- The dual operation realized directly with two groups of facets. -/
theorem face_two (hn : p+3 ≤ n) :
    Splits [B (p+1) (n+1),B (p+1) (n+1)] [Y (p+1) n] [F p n] := by
  obtain ⟨x,y,u,hx,hy,hX⟩ := copair_geometry hn
  let w := inc n ∘ Fin.cons x u
  let w' := Transfer.incline y u
  have hw := independent_inc hx
  have hw' : LinearIndependent ℂ w' := by
    apply LinearIndependent.of_comp (Transfer.tail n)
    rw [show w' = Transfer.incline y u by rfl,Transfer.incline_project]
    exact hy
  have hu : LinearIndependent ℂ (Fin.tail u) :=
    (linearIndependent_finCons.mp hx).1.comp _ (Fin.succ_injective _)
  have hd : Approaches (direct (Y (p+1) n) (Submodule.span ℂ {ιMulti ℂ p (Fin.tail u)}))
      (Transfer.faces w ⊔ Transfer.faces w') := by
    apply forward_limit
    · rw [Submodule.map_sup,Transfer.project_faces,Transfer.project_faces]
      rw [show Transfer.tail n ∘ w = Fin.cons x u by rfl,
        show Transfer.tail n ∘ w' = Fin.cons y u from Transfer.incline_project _ _]
      exact hX
    · rw [Submodule.map_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem]
      exact Transfer.pair_direction x y u
  exact (Splits.single hd).transport
    (two (as_faces hw (by omega) (by omega)) (as_faces hw' (by omega) (by omega)))
    (Preserves.refl _) (as_point hu (by omega)).preserve

#print axioms star_two
#print axioms face_two
end TR31.Node
