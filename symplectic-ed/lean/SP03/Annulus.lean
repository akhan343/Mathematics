module
public import SP03.Vertex
public import SP03.PolynomialPaths
public import SP03.Blocks

/-! A generic count for all sufficiently small nonzero scales.
The outer count is defined independently of the generic ED degree. -/
@[expose] public section
noncomputable section
namespace SP03
open Filter Topology Matrix
variable {m : ℕ}

theorem OnOpen.ray {P : Coords m → Prop} (op : OnOpen P) :
    OnOpen fun u => ∀ᶠ s in 𝓝[≠] (0:ℂ), P (s⁻¹ • u) := by
  obtain ⟨p,n,h⟩ := op
  refine ⟨p,n,fun u e => ?_⟩
  have pol : PolyFn fun t : ℂ => MvPolynomial.eval (t • u) p := by
    clear h n e
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.eval_C]; exact .const _
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul,MvPolynomial.eval_X]; exact hp.mul (PolyFn.var.mul (.const (u i)))
  have b := pol.finite_zero (t₀:=1) (by simpa)
  have small : ∀ᶠ s : ℂ in cofinite, MvPolynomial.eval (s⁻¹ • u) p ≠ 0 := by
    apply (b.image Inv.inv).subset
    intro s hs
    exact ⟨s⁻¹,not_not.mp hs,inv_inv s⟩
  exact (small.filter_mono (nhdsNE_le_cofinite 0)).mono fun s t => h _ t

theorem scaled_critical_iff (U X : ComplexMat m) {s : ℂ} (ne : s ≠ 0) :
    critical (s⁻¹ • U) X ↔ scaledCritical U s (s • X) := by
  have eq : s • (s⁻¹ • U-X) = U-s • X := by rw [smul_sub,smul_inv_smul₀ ne]
  rw [scaledCritical,← eq]
  simp only [critical,Sp,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two,
    pairing,trace_smul,smul_eq_mul,smul_right_inj (mul_ne_zero ne ne),mul_eq_zero,ne,false_or]

theorem scaled_total (m : ℕ) : OnOpen fun u : Coords m =>
    ∀ᶠ s in 𝓝[≠] (0:ℂ), Nonempty ({Y // scaledCritical (matrixOf u) s Y} ≃ Fin (edDegree m)) := by
  apply (generic_iff_open.mp (degree_spec m)).ray.mono
  intro u h
  filter_upwards [h,self_mem_nhdsWithin] with s hs ne
  obtain ⟨e⟩ := hs
  let f := (LinearEquiv.smulOfNeZero ℂ (ComplexMat m) s ne).toEquiv
  let g : {X // critical (matrixOf (s⁻¹ • u)) X} ≃ {Y // scaledCritical (matrixOf u) s Y} :=
    Equiv.subtypeEquiv f (fun X => scaled_critical_iff _ X ne)
  exact ⟨g.symm.trans ((fullEquiv _).symm.trans e)⟩

def Inside (u : Coords m) (ε : ℝ) (s : ℂ) :=
  {Y : ComplexMat m // scaledCritical (matrixOf u) s Y ∧ ‖flat Y‖ < ε}
def Outside (u : Coords m) (ε : ℝ) (s : ℂ) :=
  {Y : ComplexMat m // scaledCritical (matrixOf u) s Y ∧ ε ≤ ‖flat Y‖}

theorem vertex_inside {u : Coords m} (b : VertexBranches u) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℂ),
      Nonempty (Inside u ε s ≃ Fin (2^m)) := by
  obtain ⟨r,g,pos,an,_,_,ap⟩ := b
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds pos).filter_mono nhdsWithin_le_nhds]
    with ε p e
  have ep : 0 < ε := p
  have sml : ∀ᶠ s in 𝓝 (0:ℂ), ∀ i, ‖s • g i s‖ < ε := by
    apply eventually_all.mpr
    intro i
    have t : ContinuousAt (fun s => ‖s • g i s‖) (0:ℂ) :=
      (continuousAt_id.smul (an i).continuousAt).norm
    exact t.eventually (gt_mem_nhds (by simpa))
  filter_upwards [sml.filter_mono nhdsWithin_le_nhds,ap] with s hs h
  let f : Fin (2^m) → Inside u ε s := fun i =>
    ⟨s • matrixOf (g i s),((h.2 _).mpr ⟨i,rfl⟩).2,hs i⟩
  have inj : Function.Injective f := fun _ _ eq => h.1 (congrArg Subtype.val eq)
  have sur : Function.Surjective f := by
    rintro ⟨Y,c,n⟩
    obtain ⟨i,rfl⟩ := (h.2 Y).mp ⟨lt_trans n e,c⟩
    exact ⟨i,rfl⟩
  exact ⟨(Equiv.ofBijective _ ⟨inj,sur⟩).symm⟩

theorem complement_size {u : Coords m} {ε : ℝ} {s : ℂ}
    (all : Nonempty ({Y // scaledCritical (matrixOf u) s Y} ≃ Fin (edDegree m)))
    (inside : Nonempty (Inside u ε s ≃ Fin (2^m))) :
    Nonempty (Outside u ε s ≃ Fin (edDegree m - 2^m)) := by
  classical
  obtain ⟨e⟩ := all
  obtain ⟨b⟩ := inside
  let P := scaledCritical (matrixOf u) s
  let q := fun Y : ComplexMat m => ‖flat Y‖ < ε
  let p := fun Y : Subtype P => q Y.val
  let := Fintype.ofEquiv _ e.symm
  let i : Subtype p ≃ Fin (2^m) := (Equiv.subtypeSubtypeEquivSubtypeInter P q).trans b
  let o : {Y // ¬p Y} ≃ Outside u ε s :=
    (Equiv.subtypeSubtypeEquivSubtypeInter P (fun Y => ¬q Y)).trans
      (Equiv.subtypeEquivRight fun Y => and_congr_right fun _ => not_lt)
  have ci : Fintype.card (Subtype p) = 2^m := (Fintype.card_congr i).trans (Fintype.card_fin _)
  have ca : Fintype.card (Subtype P) = edDegree m := (Fintype.card_congr e).trans (Fintype.card_fin _)
  exact ⟨o.symm.trans (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl,ca,ci]))⟩

/-- For generic data, for every sufficiently small positive radius, for all
sufficiently small nonzero complex scales, exactly d points lie outside. -/
def ExteriorCount (m d : ℕ) := OnOpen fun u : Coords m =>
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℂ), Nonempty (Outside u ε s ≃ Fin d)

theorem exterior_exact (m : ℕ) : ExteriorCount m (edDegree m - 2^m) := by
  apply ((vertex_branches m).and (scaled_total m)).mono
  rintro u ⟨h,k⟩
  filter_upwards [vertex_inside h] with ε b
  filter_upwards [b,k] with s x y
  exact complement_size y x

theorem exterior_iff (m d : ℕ) : ExteriorCount m d ↔ edDegree m - 2^m = d := by
  constructor
  · intro h
    obtain ⟨u,h₁,h₂⟩ := ((exterior_exact m).and h).exists
    obtain ⟨ε,e₁,e₂⟩ := (h₁.and h₂).exists
    obtain ⟨s,⟨a⟩,⟨b⟩⟩ := (e₁.and e₂).exists
    simpa using Fintype.card_congr (a.symm.trans b)
  · rintro rfl
    exact exterior_exact m

theorem degree_exterior (m d : ℕ) : GenericCount m (2^m+d) ↔ ExteriorCount m d := by
  have lo : 2^m ≤ edDegree m := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) m).trans (power_lower m)
  rw [generic_iff_degree,exterior_iff]
  omega

theorem rank_four_exterior : GenericCount 4 31392 ↔ ExteriorCount 4 31376 :=
  degree_exterior 4 31376

theorem rank_four_vertex : OnOpen fun u : Coords 4 =>
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℂ),
      Nonempty (Inside u ε s ≃ Fin 16) :=
  (vertex_branches 4).mono fun _ h => vertex_inside h

end SP03
end
