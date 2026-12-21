module
public import SP03.Blocks
public import SP03.RationalPaths
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! Counts from two simultaneous perturbations. An off-block solution
only needs to be simple at the starting datum. -/
@[expose] public section
noncomputable section
namespace SP03
open Filter Topology Matrix
variable {ι : Type} {m n : ℕ}

theorem independent_near [Finite ι] (u : ι → ℂ) {P : (ι → ℂ) → Prop}
    (h : ∀ᶠ w in 𝓝 u, P w) :
    ∃ w, AlgebraicIndependent ℚ w ∧ P w := by
  have o : OnOpen (fun _ : ι → ℂ => True) := ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨v,a,_⟩ := independent_on_open o
  let L (t : ℂ) (i : ι) := v i + t * (u i - v i)
  have l : ∀ i, PolyFn fun t => L t i :=
    fun i => (PolyFn.const _).add (PolyFn.var.mul (.const _))
  have z : L 0 = v := by ext i; simp [L]
  have e : L 1 = u := by ext i; simp [L]
  have c : Continuous L := by unfold L; fun_prop
  have near : ∀ᶠ t in 𝓝 (1:ℂ), P (L t) := (c.tendsto 1).eventually (e.symm ▸ h)
  obtain ⟨t,g,q⟩ := ((dependent_countable l (by rwa [z])).dense_compl ℂ).inter_nhds_nonempty near
  exact ⟨L t, not_not.mp g,q⟩

def ListIn (u : Coords m) (ι : Type) (S : Set (Coords m)) : Prop :=
  ∃ x : ι → Coords m, Function.Injective x ∧ ∀ i, x i ∈ S ∧ fullSystem u (x i) = 0

theorem persist_list [Finite ι] (u : Coords m) (x : ι → Coords m) (inj : Function.Injective x)
    (eq : ∀ i, fullSystem u (x i) = 0) (reg : ∀ i, RegularAt (fullSystem u) (x i))
    (S : Set (Coords m)) (nb : ∀ i, S ∈ 𝓝 (x i)) :
    ∀ᶠ w in 𝓝 u, ListIn w ι S := by
  let V (i : ι) := {y | ∀ j, i ≠ j → dist y (x i) < dist y (x j)}
  have near (i) : S ∩ V i ∈ 𝓝 (x i) := by
    apply inter_mem (nb i)
    change ∀ᶠ y in 𝓝 (x i), ∀ j, i ≠ j → dist y (x i) < dist y (x j)
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    have l : dist (x i) (x i) < dist (x i) (x j) := by
      rw [dist_self]; exact dist_pos.mpr (inj.ne h)
    have t : ∀ᶠ y in 𝓝 (x i), dist y (x i) < dist y (x j) :=
      (isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).mem_nhds l
    exact t.mono fun _ e _ => e
  have all : ∀ᶠ w in 𝓝 u, ∀ i, ∃ y ∈ S ∩ V i, fullSystem w y = 0 := by
    apply eventually_all.mpr
    intro i
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (near i)
    have cs : ContDiff ℂ 1 (liftSystem (fullSystem (m:=m))) :=
      contDiff_fst.prodMk (full_smooth m)
    have a := cs.hasStrictFDerivAt (x:=(u,x i)) one_ne_zero
    have l := lift_surj (F:=fullSystem) a.hasFDerivAt (reg i)
    filter_upwards [persist_one (eq i) a l (half_pos hr)] with w hw
    obtain ⟨y,hy,h⟩ := hw
    exact ⟨y,sub (Metric.closedBall_subset_ball (half_lt_self hr) hy),h⟩
  filter_upwards [all] with w hw
  choose y mem hz using hw
  refine ⟨y,?_,fun i => ⟨(mem i).1,hz i⟩⟩
  intro i j e
  by_contra hn
  have t := (mem i).2 j hn
  rw [e] at t
  exact t.not_ge ((mem j).2 i (Ne.symm hn)).le

def jointBlock (w : Entry m ⊕ Entry n → ℂ) : Coords (m+n) :=
  flat (block (matrixOf (w ∘ Sum.inl)) (matrixOf (w ∘ Sum.inr)))

theorem jointBlock_continuous : Continuous (jointBlock (m:=m) (n:=n)) := by
  apply continuous_pi
  rintro ⟨i,j⟩
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  simp only [jointBlock,flat,block_apply]
  rcases i with i|i <;> rcases j with j|j <;>
    simp [matrixOf] <;> first | exact continuous_const | exact continuous_apply _


def Crosses (m n : ℕ) (M : ComplexMat (m+n)) : Prop :=
  ∃ i j, M (mergeIdx m n (.inl i)) (mergeIdx m n (.inr j)) ≠ 0

theorem crosses_open (m n : ℕ) : IsOpen {x : Coords (m+n) | Crosses m n (matrixOf x)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨i,j,hx⟩
  let k := (mergeIdx m n (.inl i),mergeIdx m n (.inr j))
  have h : ∀ᶠ y : Coords (m+n) in 𝓝 x, y k ≠ 0 :=
    ((continuous_apply k).tendsto x).eventually (isOpen_ne.eventually_mem hx)
  exact h.mono fun _ e => ⟨i,j,e⟩

theorem split_solutions {w : Entry m ⊕ Entry n → ℂ} (a : AlgebraicIndependent ℚ w) :
    ∃ z : Fin (edDegree m * edDegree n) → Coords (m+n), Function.Injective z ∧
      (∀ i, fullSystem (jointBlock w) (z i) = 0) ∧
      (∀ i, RegularAt (fullSystem (jointBlock w)) (z i)) ∧
      ∀ i, ¬Crosses m n (matrixOf (z i)) := by
  let u := w ∘ Sum.inl
  let v := w ∘ Sum.inr
  have au := a.comp Sum.inl Sum.inl_injective
  have av := a.comp Sum.inr Sum.inr_injective
  obtain ⟨p⟩ := independent_count au
  obtain ⟨q⟩ := independent_count av
  let roots := finProdFinEquiv.symm.trans (Equiv.prodCongr p.symm q.symm)
  let Z i := block (roots i).1.val (roots i).2.val
  let U := matrixOf u
  let V := matrixOf v
  have crit (i) : critical (block U V) (Z i) :=
    block_critical (roots i).1.property (roots i).2.property
  refine ⟨fun i => flat (Z i),?_,fun i => (full_zero _ _).mpr (crit i),?_,?_⟩
  · intro i j eq
    have e : Z i = Z j := congrArg matrixOf eq
    obtain ⟨h,k⟩ := block_inj.mp e
    exact roots.injective (Prod.ext (Subtype.ext h) (Subtype.ext k))
  · intro i
    let X := (roots i).1.val
    let Y := (roots i).2.val
    obtain ⟨D,hD⟩ := independent_free a
      (Sum.elim (flat (std m ℂ * X * std m ℂ)) (flat (std n ℂ * Y * std n ℂ)))
    have dx : md D U = std m ℂ * X * std m ℂ := by ext j k; exact hD (.inl (j,k))
    have dy : md D V = std n ℂ * Y * std n ℂ := by ext j k; exact hD (.inr (j,k))
    have cx := (roots i).1.property
    have cy := (roots i).2.property
    exact shift_regular (crit i).1 (block_shift
      (shift_fixed cx (free_bijective (independent_free au) cx).1 dx)
      (shift_fixed cy (free_bijective (independent_free av) cy).1 dy))
  · rintro i ⟨j,k,h⟩
    simp [Z,block_apply] at h

/-- A strict improvement on the product lower bound whenever a block
datum has an additional simple critical point with an off-block entry. -/
theorem extra_blocks [Fintype ι] (U : ComplexMat m) (V : ComplexMat n)
    (X : ι → ComplexMat (m+n)) (inj : Function.Injective X)
    (cr : ∀ i, critical (block U V) (X i))
    (reg : ∀ i, Function.Injective (linOp (block U V) (X i)))
    (off : ∀ i, Crosses m n (X i)) :
    edDegree m * edDegree n + Fintype.card ι ≤ edDegree (m+n) := by
  let x i := flat (X i)
  choose a b h using off
  let k i := (mergeIdx m n (.inl (a i)),mergeIdx m n (.inr (b i)))
  let r i := ‖x i (k i)‖ / 2
  have pos (i) : 0 < ‖x i (k i)‖ := norm_pos_iff.mpr (h i)
  let S := {y : Coords (m+n) | ∃ i, r i < ‖y (k i)‖}
  have hs (i) : S ∈ 𝓝 (x i) := by
    have a : ∀ᶠ y : Coords (m+n) in 𝓝 (x i), r i < ‖y (k i)‖ :=
      (isOpen_lt continuous_const (continuous_apply (k i)).norm).mem_nhds (half_lt_self (pos i))
    exact a.mono fun _ l => ⟨i,l⟩
  let u := Sum.elim (flat U) (flat V)
  have ix : Function.Injective x := fun _ _ e => inj (congrArg matrixOf e)
  have first : ∀ᶠ v in 𝓝 (jointBlock u), ListIn v ι S :=
    persist_list (jointBlock u) x ix (fun i => (full_zero _ _).mpr (cr i))
      (fun i => regular_of_surj (LinearMap.surjective_of_injective (reg i)))
      S hs
  let P := fun w => ∀ᶠ v in 𝓝 (jointBlock (m:=m) (n:=n) w), ListIn v ι S
  have near : ∀ᶠ w in 𝓝 u, P w :=
    (jointBlock_continuous.tendsto u).eventually first.eventually_nhds
  obtain ⟨w,aw,pw⟩ := independent_near u near
  obtain ⟨z,iz,eq,rz,oz⟩ := split_solutions aw
  let T := {y : Coords (m+n) | ∀ i, ‖y (k i)‖ < r i}
  have nb (j) : T ∈ 𝓝 (z j) := by
    change ∀ᶠ y in 𝓝 (z j), ∀ i, ‖y (k i)‖ < r i
    apply eventually_all.mpr
    intro i
    have e : z j (k i) = 0 := by
      by_contra ne
      exact oz j ⟨a i,b i,ne⟩
    apply (isOpen_lt (continuous_apply (k i)).norm continuous_const).mem_nhds
    change ‖z j (k i)‖ < r i
    rw [e,norm_zero]
    exact half_pos (pos i)
  have second := persist_list (jointBlock w) z iz eq rz T nb
  obtain ⟨v,⟨⟨r,ir,hr⟩,⟨q,iq,hq⟩⟩,⟨e⟩⟩ := generic_near (degree_spec (m+n))
    (jointBlock w) (second.and pw)
  let F := Fin (edDegree m * edDegree n)
  let f : F ⊕ ι → {X // critical (matrixOf v) X} := fun j =>
    ⟨matrixOf (Sum.elim r q j), (full_zero _ _).mp (by
      rcases j with j|j
      · exact (hr j).2
      · exact (hq j).2)⟩
  have fi : Function.Injective f := by
    intro j k a
    apply Function.Injective.sumElim ir iq _ (matrixOf_inj (congrArg Subtype.val a))
    intro i l eq'
    have s : r i ∈ S := eq'.symm ▸ (hq l).1
    obtain ⟨j,hj⟩ := s
    exact hj.not_ge ((hr i).1 j).le
  simpa [F] using Fintype.card_le_of_injective (e ∘ f) (e.injective.comp fi)

end SP03
end
