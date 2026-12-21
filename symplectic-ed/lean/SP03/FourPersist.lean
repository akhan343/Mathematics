module
public import SP03.FourSystem

/-! Persistence for the special diagonal solutions and for general data. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

open Filter Topology
abbrev X (m : ℕ) := Full m 2 → ℂ
variable {d : Idx m → ℂ} {x : X m} {n : Fin 4 → Idx m}
theorem stdJ : std m ℂ=J m ℂ := std_blocks

theorem good (t : Valid d (point x) (readV x))
    (h : Nice n d (point x) (readV x)) : Good (diagonal d) x := by
  rw [roots_iff,rows_apply,stdJ,← valid_iff]
  refine ⟨⟨?_,?_⟩,t⟩
  obtain ⟨a,b,c⟩ := h.1
  · rw [isUnit_iff_ne_zero,det_diagonal,Finset.prod_ne_zero_iff]
    intro i _
    fin_cases i
    · exact a
    · exact b
  · intro i j e
    rw [isUnit_iff_ne_zero,sub_ne_zero]
    fin_cases i <;> fin_cases j
    · exact False.elim (e rfl)
    · exact h.1.2.2
    · exact Ne.symm h.1.2.2
    · exact False.elim (e rfl)

theorem rigid (i : Function.Injective n) (h : Nice n d (point x) (readV x))
    (t : Valid d (point x) (readV x)) : Rigid (rows 2 (diagonal d)) x := by
  intro z b
  let w := jet x z
  have l : (diagonal d).map liftC=diagonal (liftC ∘ d) := by
    apply Matrix.ext
    intro i j
    simp [diagonal_apply,apply_ite liftC]
  have e : Valid (liftC ∘ d) (point w) (readV w) := by
    rw [valid_iff]
    funext j
    have u := b j
    rw [(good t h).zero,Pi.zero_apply,map_zero,rows_eval,stdJ,map_J,l] at u
    exact u
  have a : base ∘ w=x := rfl
  obtain ⟨k,r⟩ := fixed i h t e (by rw [← map_points,a]) (fun j => by rw [← map_read,a])
  have g : w=liftC ∘ x := view_eq (by rw [k,map_points]) (fun j => by rw [r,map_read])
  exact funext fun j => congrArg TrivSqZeroExt.snd (congrFun g j)

theorem smooth_system {ι : Type} [Fintype ι]
    (U : (ι → ℂ) → ComplexMat m) (a : ∀ i j, ContDiff ℂ 1 (fun d => U d i j)) :
    ContDiff ℂ 1 (fun v : (ι → ℂ) × X m => polys (rows 2 (U v.1)) v.2) := by
  simp only [rows_apply]
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i =>
    simp only [system,Sum.elim_inl]
    have k := contDiff_pi.mp (smooth (rows 2 (0 : ComplexMat m))) (.inl i)
    simp only [rows_apply,system,Sum.elim_inl] at k
    exact k.comp contDiff_snd
  | inr i =>
    have h (j : Row m 2) : ContDiff ℂ 1 (fun v : (ι → ℂ) × X m =>
        op (std m ℂ) (U v.1) (par v.2) i j) := by
      have b (i j) : ContDiff ℂ 1 (fun v : (ι → ℂ) × X m => U v.1 i j) :=
        (a i j).comp contDiff_fst
      cases i <;> cases j <;>
        simp [op,operator,twoSided,alt,diagP,par,diagonal_apply] <;>
        (try split_ifs) <;> fun_prop
    simp only [system,Sum.elim_inr,mulVec,dotProduct]
    apply ContDiff.sum
    intro j _
    exact (h j).mul (by unfold vec; fun_prop)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem deform (U : (ι → ℂ) → ComplexMat m)
    (a : ∀ i j, ContDiff ℂ 1 (fun d => U d i j))
    (d : ι → ℂ) (x : κ → X m) (inj : Function.Injective x)
    (z : ∀ i, polys (rows 2 (U d)) (x i)=0) (b : ∀ i, Rigid (rows 2 (U d)) (x i))
    (Q : (ι → ℂ) → X m → Prop)
    (nb : ∀ i, ∀ᶠ w in 𝓝 (d,x i), Q w.1 w.2) :
    ∃ (e : ι → ℂ) (y : κ → X m), AlgebraicIndependent ℚ e ∧ Function.Injective y ∧
      ∀ i, Q e (y i) ∧ polys (rows 2 (U e)) (y i)=0 := by
  let V (i : κ) := {y | ∀ j, i ≠ j → dist y (x i) < dist y (x j)}
  have near (i : κ) : V i ∈ 𝓝 (x i) := by
    change ∀ᶠ y in 𝓝 (x i), ∀ j, i ≠ j → dist y (x i) < dist y (x j)
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    have l : dist (x i) (x i) < dist (x i) (x j) := by
      rw [dist_self]; exact dist_pos.mpr (inj.ne h)
    have e : ∀ᶠ y in 𝓝 (x i), dist y (x i) < dist y (x j) :=
      (isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).mem_nhds l
    exact e.mono fun _ ht _ => ht
  let G := fun v : (ι → ℂ) × X m => (v.1,polys (rows 2 (U v.1)) v.2)
  have g : ContDiff ℂ 1 G := contDiff_fst.prodMk (smooth_system U a)
  have all : ∀ᶠ e in 𝓝 d, ∀ i, ∃ y, Q e y ∧ y ∈ V i ∧ polys (rows 2 (U e)) y=0 := by
    apply eventually_all.mpr
    intro i
    have t := g.hasStrictFDerivAt (x:=(d,x i)) one_ne_zero
    have r := lift_surj (F:=fun u v => polys (rows 2 (U u)) v) t.hasFDerivAt (b i).regular
    have n : ∀ᶠ v in 𝓝 (d,x i), Q v.1 v.2 ∧ v.2 ∈ V i :=
      (nb i).and ((continuous_snd.tendsto (d,x i)).eventually_mem (near i))
    have p := image_mem_map (m:=G) n
    rw [t.map_nhds_eq_of_surj r, show G (d,x i)=(d,0) by simp [G,z]] at p
    have cont : Continuous (fun v : ι → ℂ => (v,(0 : X m))) := continuous_id.prodMk continuous_const
    filter_upwards [(cont.tendsto d).eventually_mem p] with e h
    obtain ⟨⟨u,y⟩,⟨q,v⟩,k⟩ := h
    change (u,polys (rows 2 (U u)) y) = (e,0) at k
    obtain ⟨rfl,l⟩ := Prod.mk.inj k
    exact ⟨y,q,v,l⟩
  obtain ⟨e,t,p⟩ := independent_near d all
  choose y u v w using p
  refine ⟨e,y,t,?_,fun i => ⟨u i,w i⟩⟩
  intro i j e
  by_contra h
  have l := v i j h
  rw [e] at l
  exact lt_asymm l (v j i (Ne.symm h))

end SP03.Series.Gauge.Slice.Four
end
