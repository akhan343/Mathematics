module
public import TR31.OrbitChainBound
public import TR31.OrbitFund
public import TR31.TransferStandard

/-! # Geometric induction on the list of degree-preserving cuts -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module Large exteriorPower
open Transfer (V inside front inc faces upFrame independent_frame frame_equiv
  independent_inc upFrame_li move_tangent move_star tangent_avoids tangent_through
  star_avoids star_whole star_pair faces_rank simple_ne)
variable {p b n h A B x y z w t : ℕ}

lemma reverse_of_front {U : Space (p+1) (n+1)} {Y : Space p n}
    (h : Y.map (front p n) ≤ U) :
    ∀ x ∈ Y, ∃ y, inside (p+1) n y + front p n x ∈ U := by
  intro x hx
  exact ⟨0,by rw [map_zero,zero_add]; exact h ⟨_,hx,rfl⟩⟩

/-- Chain induction. Each step retains the cluster shape after one
coordinate permutation, allowing all remaining cuts in the left child. -/
theorem chain (hp : 3 ≤ p) (plan : Chain (p+1) h b A B) :
    ∀ {n : ℕ} {u : Fin (p+1) → V n} {v : Fin p → V n} {H : Space (p+1) n},
      n=p+1+b → LinearIndependent ℂ u → LinearIndependent ℂ v → Nested p H →
      Good (three A B h (wedgeTangent ℂ u) (Transfer.star v) H) (cost (p+1) b A B h) := by
  induction plan with
  | @stop b A B hb large small =>
    intro n u v H hn hu hv hH
    exact chain_stop (by omega) hb hn large small
      (by rw [wedgeTangent_finrank (by omega) hu,show finrank ℂ (V n)=n by simp [V],
        show n-(p+1)=b by omega])
      ((Transfer.star_rank hv).trans (by omega)) (hH.width hn)
  | @step b A B x y z w t hb ordinary stars space large small total _ ih =>
    intro n u v H hn hu hv hH
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have hm : m=p+b := by omega
    obtain ⟨u',hu'⟩ := independent_frame (show p+1≤m by omega)
    obtain ⟨v',hv'⟩ := independent_frame (show p≤m by omega)
    obtain ⟨gx,hx⟩ := frame_equiv hu (independent_inc hu')
    obtain ⟨gy,hy⟩ := frame_equiv hu (upFrame_li hv')
    obtain ⟨gz,hz⟩ := frame_equiv hv (independent_inc hv')
    obtain ⟨gw,_,W,_,hw,_,hW⟩ := star_whole hv hm (by omega)
    obtain ⟨gt,gt',L,T,hl,ht,hL,hT⟩ := star_pair hv hm (by omega) (by omega)
    obtain ⟨gh,H',F,hH',hF,hh,hf⟩ := hH.peel (by omega)
    let Z := Submodule.span ℂ {ιMulti ℂ p v'}
    let X := six x y z w t h (wedgeTangent ℂ u') (Transfer.star v') (Transfer.star v') ⊥ L H'
    let Y := six x y z w t h (faces u') (wedgeTangent ℂ v') Z W T F
    have hXi := ih (n:=m) (by omega) hu' hv' hH'
    have hX : Good X (cost (p+1) (b-1) x (z+y) h + t) :=
      fund hXi hL (by rwa [show m=p+1+b-1 by omega])
    have hYi : ∀ i, finrank ℂ (Y i) = rdim (p+1) b (3*(p+1)) x y z w t h i := by
      rintro (i|i|i|i|i|i)
      · exact faces_rank hu'
      · change finrank ℂ (wedgeTangent ℂ v') = p*b+1
        rw [wedgeTangent_finrank (by omega) hv',show finrank ℂ (V m)=m by simp [V],
          show m-p=b by omega]
      · exact finrank_span_singleton (simple_ne hv')
      · exact hW
      · exact hT
      · exact hF
    have hY := chain_right (by omega) hb (n:=m) (by omega) large small total (Y:=Y) hYi
    rw [cost_sum (by omega) hb ordinary stars]
    apply ungroup ordinary stars gx gy gz gw gt gt' gh
    rw [move_tangent,move_tangent,move_star,hx,hy,hz]
    apply reverse_cut _ _ hX hY
    · rintro (i|i|i|i|i|i)
      · exact le_sup_left.trans (tangent_avoids u')
      · exact le_sup_left.trans (tangent_through v')
      · exact le_sup_left.trans (star_avoids v')
      · change (⊥ : Space (p+1) m).map _ ≤ _
        simp
      · exact hl
      · exact hh
    · rintro (i|i|i|i|i|i)
      · exact reverse_of_front (le_sup_right.trans (tangent_avoids u'))
      · exact reverse_of_front (le_sup_right.trans (tangent_through v'))
      · exact reverse_of_front (le_sup_right.trans (star_avoids v'))
      · exact reverse_of_front hw
      · exact ht
      · exact reverse_of_front hf

#print axioms chain
end TR31.Orbit
