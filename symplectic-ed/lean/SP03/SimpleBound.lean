module
public import SP03.Quadrics
public import SP03.Persistence
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! Persistence of a finite list and a simple-zero bound for a square
system of quadrics. No properness or restrictions at infinity are needed. -/
@[expose] public section
noncomputable section
namespace SP03
open Filter Topology
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

def RegularAt (g : V → V) (x : V) : Prop :=
  ∀ y : V, ∃ z : V, HasDerivAt (fun t : ℂ => g (x + t • z)) y 0

theorem line_deriv (x z : V) : HasDerivAt (fun t : ℂ => x + t • z) z 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const z).const_add x

theorem lift_surj {F : E → V → V} {u : E} {x : V}
    {L : (E × V) →L[ℂ] (E × V)}
    (h : HasFDerivAt (fun p : E × V => (p.1,F p.1 p.2)) L (u,x))
    (r : RegularAt (F u) x) : L.toLinearMap.range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  rintro ⟨s,w⟩
  have e : (L (s,0)).1 = s := by
    let c := fun t : ℂ => (u + t • s,x)
    have hl : HasFDerivAt (fun p : E × V => (p.1,F p.1 p.2)) L (c 0) := by simpa [c]
    have hf : HasDerivAt (fun t : ℂ => u + t • s) (L (s,0)).1 0 :=
      (hl.comp_hasDerivAt (0 : ℂ) ((line_deriv u s).prodMk (hasDerivAt_const _ x))).fst
    exact hf.unique (line_deriv u s)
  obtain ⟨z,hz⟩ := r (w - (L (s,0)).2)
  have e' : L (0,z) = (0,w - (L (s,0)).2) := by
    let c := fun t : ℂ => (u,x + t • z)
    have hl : HasFDerivAt (fun p : E × V => (p.1,F p.1 p.2)) L (c 0) := by simpa [c]
    exact (hl.comp_hasDerivAt (0 : ℂ)
      ((hasDerivAt_const _ u).prodMk (line_deriv x z))).unique ((hasDerivAt_const _ u).prodMk hz)
  refine ⟨(s,0) + (0,z), ?_⟩
  change L _ = _
  rw [map_add,e']
  exact Prod.ext (by simp [e]) (by simp)

variable {ι : Type} [Fintype ι] {n : ℕ}

def deformPower (k : ℕ) (g : (ι → ℂ) → ι → ℂ) (t : ℂ) (x : ι → ℂ) : ι → ℂ :=
  g x + t • (fun i => x i ^ (k+1))

variable (k : ℕ)

theorem power_persist {g : (ι → ℂ) → ι → ℂ} (c : ContDiff ℂ 1 g)
    {x : ι → ℂ} (eq : g x = 0) (r : RegularAt g x)
    {U : Set (ι → ℂ)} (hu : U ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∃ y ∈ U, deformPower k g t y = 0 := by
  let G (p : ℂ × (ι → ℂ)) := (p.1,deformPower k g p.1 p.2)
  have cg : ContDiff ℂ 1 G := by
    unfold G deformPower
    fun_prop
  have d := cg.hasStrictFDerivAt (x:=(0,x)) one_ne_zero
  have rg : RegularAt (deformPower k g 0) x := by rwa [show deformPower k g 0 = g by funext a; simp [deformPower]]
  have s := lift_surj (F:=deformPower k g) d.hasFDerivAt rg
  have near : {p : ℂ × (ι → ℂ) | p.2 ∈ U} ∈ 𝓝 (0,x) :=
    (continuous_snd.tendsto (0,x)) hu
  have hit := image_mem_map (m := G) near
  rw [d.map_nhds_eq_of_surj s, show G (0,x) = (0,0) by simp [G,deformPower,eq]] at hit
  have cont : Continuous (fun t : ℂ => (t,(0 : ι → ℂ))) := continuous_id.prodMk continuous_const
  filter_upwards [(cont.tendsto 0).eventually_mem hit] with t ht
  obtain ⟨⟨a,y⟩,hy,he⟩ := ht
  change (a,deformPower k g a y) = (t,0) at he
  obtain ⟨rfl,e⟩ := Prod.mk.inj he
  exact ⟨y,hy,e⟩

theorem power_persist_many {g : (ι → ℂ) → ι → ℂ} (c : ContDiff ℂ 1 g)
    (x : Fin n → ι → ℂ) (inj : Function.Injective x)
    (eq : ∀ i, g (x i) = 0) (reg : ∀ i, RegularAt g (x i)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), Many (deformPower k g t) n := by
  let U (i : Fin n) := {y | ∀ j, i ≠ j → dist y (x i) < dist y (x j)}
  have nb (i : Fin n) : U i ∈ 𝓝 (x i) := by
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
  have all : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, ∃ y ∈ U i, deformPower k g t y = 0 :=
    eventually_all.mpr fun i => power_persist k c (eq i) (reg i) (nb i)
  filter_upwards [all] with t ht
  choose y hy he using ht
  refine ⟨y,?_,he⟩
  intro i j e
  by_contra h
  have a := hy i j h
  rw [e] at a
  exact lt_asymm a (hy j i (Ne.symm h))

theorem simple_polynomial_bound {g : (ι → ℂ) → ι → ℂ} (c : ContDiff ℂ 1 g)
    (p : ι → MvPolynomial ι ℂ) (rep : ∀ x i, MvPolynomial.eval x (p i) = g x i)
    (deg : ∀ i, (p i).totalDegree ≤ k+1)
    (x : Fin n → ι → ℂ) (inj : Function.Injective x) (eq : ∀ i, g (x i) = 0)
    (reg : ∀ i, RegularAt g (x i)) : n ≤ (k+1) ^ Fintype.card ι := by
  have all := power_persist_many k c x inj eq reg
  obtain ⟨S,fin,b⟩ := power_bound p deg n
  obtain ⟨t,ht,ok⟩ := (infinite_of_mem_nhds (0 : ℂ) all).exists_notMem_finite fin
  have e : powered k p t = deformPower k g t := by
    funext v i
    simp [deformPower,powered,rep]
  exact b t ok (e.symm ▸ (show Many (deformPower k g t) n from ht))

def deform (g : (ι → ℂ) → ι → ℂ) (t : ℂ) (x : ι → ℂ) : ι → ℂ :=
  g x + t • (fun i => x i ^ 2)

theorem deform_persist {g : (ι → ℂ) → ι → ℂ} (c : ContDiff ℂ 1 g)
    {x : ι → ℂ} (eq : g x = 0) (r : RegularAt g x)
    {U : Set (ι → ℂ)} (hu : U ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∃ y ∈ U, deform g t y = 0 :=
  power_persist 1 c eq r hu

theorem persist_many {g : (ι → ℂ) → ι → ℂ} (c : ContDiff ℂ 1 g)
    (x : Fin n → ι → ℂ) (inj : Function.Injective x)
    (eq : ∀ i, g (x i) = 0) (reg : ∀ i, RegularAt g (x i)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), Many (deform g t) n := by
  exact power_persist_many 1 c x inj eq reg

theorem simple_quadratic_bound {g : (ι → ℂ) → ι → ℂ} (c : ContDiff ℂ 1 g)
    (p : ι → MvPolynomial ι ℂ) (rep : ∀ x i, MvPolynomial.eval x (p i) = g x i)
    (deg : ∀ i, (p i).totalDegree ≤ 2) (many : Many g n)
    (reg : ∀ x, g x = 0 → RegularAt g x) : n ≤ 2 ^ Fintype.card ι := by
  obtain ⟨x,inj,eq⟩ := many
  exact simple_polynomial_bound 1 c p rep deg x inj eq fun i => reg _ (eq i)

end SP03
