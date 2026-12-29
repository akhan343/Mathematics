module
public import TR31.TransferSingle
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-! Two one-slot tangent spaces can trade a common projected line for a
new vector in the complementary exterior degree. -/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower Orbit
variable {p n b : ℕ}

theorem star_mem {u : Fin p → V n} {z} (h : z ∈ star u) :
    ∃ a, ιMulti ℂ (p+1) (Fin.cons a u) = z := by
  let f := (prepend p n).flip (ιMulti ℂ p u)
  have hf (a) : f a = ιMulti ℂ (p+1) (Fin.cons a u) := prepend_apply a u
  unfold star at h
  simp_rw [← hf] at h ⊢
  have he : Submodule.span ℂ (Set.range fun y => f y) = LinearMap.range f :=
    Submodule.span_eq (LinearMap.range f)
  rw [he] at h
  exact h

theorem star_shared (x y : V n) (u : Fin p → V n) :
    ιMulti ℂ (p+2) (Fin.cons x (Fin.cons y u)) ∈
      star (Fin.cons x u) ⊓ star (Fin.cons y u) := by
  refine ⟨?_, Submodule.subset_span ⟨x,rfl⟩⟩
  rw [swap_first]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨y,rfl⟩)

theorem star_intersection {x y : V n} {u : Fin p → V n}
    (hxy : LinearIndependent ℂ (Fin.cons x (Fin.cons y u))) :
    star (Fin.cons x u) ⊓ star (Fin.cons y u) =
      Submodule.span ℂ {ιMulti ℂ (p+2) (Fin.cons x (Fin.cons y u))} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr (star_shared x y u))
  intro w hw
  obtain ⟨a,ha⟩ := star_mem hw.1
  obtain ⟨c,hc⟩ := star_mem hw.2
  have hzero : ιMulti ℂ (p+3) (Fin.cons c (Fin.cons x (Fin.cons y u))) = 0 := by
    rw [swap_first, ← prepend_apply,hc,← ha,prepend_apply]
    rw [AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := Fin.succ (Fin.succ 0))
      rfl (Fin.succ_ne_zero _).symm,neg_zero]
  have hem : c ∈ Submodule.span ℂ (Set.range (Fin.cons x (Fin.cons y u))) := by
    by_contra h
    exact simple_ne (hxy.finCons h) hzero
  rw [Fin.range_cons,Submodule.mem_span_insert] at hem
  obtain ⟨t,z,hz,rfl⟩ := hem
  have hz' : ιMulti ℂ (p+2) (Fin.cons z (Fin.cons y u)) = 0 := by
    apply AlternatingMap.map_linearDependent
    exact fun hh => (linearIndependent_finCons.mp hh).2 hz
  rw [← hc,← prepend_apply (t • x + z) (Fin.cons y u),map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    prepend_apply,prepend_apply,hz',add_zero]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

def tilted (z : V n) (s : Fin p → V n) : Fin (p+1) → V (n+1) :=
  Fin.cons (e n + inc n z) (inc n ∘ s)

theorem tilted_lift {u : Fin p → V n} {w} (hw : w ∈ star u) (z : V n) :
    inside (p+2) n (prepend (p+1) n z w) + front (p+1) n w ∈ star (tilted z u) := by
  obtain ⟨a,rfl⟩ := star_mem hw
  rw [prepend_apply,inside_apply,cons_map,cons_map,front_apply,cons_map,
    add_comm (ιMulti ℂ (p+2) _),← prepend_apply (e n),← prepend_apply (inc n z),← LinearMap.add_apply,← map_add,prepend_apply,swap_first]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨inc n a,rfl⟩)

theorem star_split {x y z : V n} {u : Fin p → V n} (hn : n=p+2+b)
    (h : LinearIndependent ℂ (Fin.cons z (Fin.cons x (Fin.cons y u)))) :
    Reverse (star (upFrame (Fin.cons x u)) ⊔ star (tilted z (Fin.cons y u))) 1 (2*b+1) := by
  let w := ιMulti ℂ (p+2) (Fin.cons x (Fin.cons y u))
  let a := star (Fin.cons x u)
  let c := star (Fin.cons y u)
  have hxy := (linearIndependent_finCons.mp h).1
  have hy := (linearIndependent_finCons.mp hxy).1
  have hx : LinearIndependent ℂ (Fin.cons x u) := by
    have he := hxy.comp (Fin.succ (0 : Fin (p+1))).succAbove Fin.succAbove_right_injective
    rw [Fin.cons_comp_succ_succAbove] at he
    exact he
  have hw : w ∈ a ⊓ c := star_shared _ _ _
  let M := star (upFrame (Fin.cons x u)) ⊔ star (tilted z (Fin.cons y u))
  have ha : ∀ v ∈ a, front (p+2) n v ∈ M :=
    fun _ hv => Submodule.mem_sup_left (star_through _ (Submodule.mem_map_of_mem hv))
  have hc : ∀ v ∈ c, inside (p+3) n (prepend (p+2) n z v) + front (p+2) n v ∈ M :=
    fun _ hv => Submodule.mem_sup_right (tilted_lift hv z)
  refine ⟨Submodule.span ℂ {prepend (p+2) n z w},a ⊔ c,?_,?_,?_,?_⟩
  · rw [Submodule.map_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem]
    simpa using M.sub_mem (hc w hw.2) (ha w hw.1)
  · intro v hv
    obtain ⟨i,hi,j,hj,rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨prepend _ _ z j, by rw [map_add,add_comm _ (front _ _ j),← add_assoc]
                               exact M.add_mem (hc j hj) (ha i hi)⟩
  · rw [finrank_span_singleton]
    unfold w
    rw [prepend_apply]
    exact simple_ne h
  · have he := Submodule.finrank_sup_add_finrank_inf_eq a c
    have hd : finrank ℂ ↥(a ⊓ c) = 1 := by
      rw [show a ⊓ c = _ from star_intersection hxy,finrank_span_singleton (simple_ne hxy)]
    have haf : finrank ℂ a = b+1 := (star_rank hx).trans (by omega)
    have hcf : finrank ℂ c = b+1 := (star_rank hy).trans (by omega)
    omega

theorem star_pair {s : Fin p → V (n+1)} (hs : LinearIndependent ℂ s) (hn : n=p+b)
    (hp : 2 ≤ p) (hb : 1 ≤ b) : ∃ g h, Reverse (move g (star s) ⊔ move h (star s)) 1 (2*b+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, p = k+2 := ⟨p-2,by omega⟩
  obtain ⟨w,hw⟩ := independent_frame (show k+3 ≤ n by omega)
  obtain ⟨z,x,y,u,h⟩ : ∃ (z x y : V n) (u : Fin k → V n),
      LinearIndependent ℂ (Fin.cons z (Fin.cons x (Fin.cons y u))) := by
    refine ⟨w 0,Fin.tail w 0,Fin.tail (Fin.tail w) 0,Fin.tail (Fin.tail (Fin.tail w)),?_⟩
    simpa only [Fin.cons_self_tail] using hw
  have hxy := (linearIndependent_finCons.mp h).1
  have hx : LinearIndependent ℂ (Fin.cons x u) := by
    have he := hxy.comp (Fin.succ (0 : Fin (k+1))).succAbove Fin.succAbove_right_injective
    rw [Fin.cons_comp_succ_succAbove] at he
    exact he
  have hy : LinearIndependent ℂ (tilted z (Fin.cons y u)) :=
    independent_cons (linearIndependent_finCons.mp hxy).1 (by simp)
  obtain ⟨g,hg⟩ := frame_equiv hs (upFrame_li hx)
  obtain ⟨f,hf⟩ := frame_equiv hs hy
  exact ⟨g,f,by rw [move_star,move_star,hg,hf]; exact star_split hn h⟩

#print axioms star_pair
end TR31.Transfer
