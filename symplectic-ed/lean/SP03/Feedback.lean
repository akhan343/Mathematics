module
public import SP03.AnalyticBranches

/-! Uniform completeness near the vertex. A potentially unbounded z
is controlled using only the smallness of s • z, by treating it as a
solution with a nearby parameter. -/
@[expose] public section
noncomputable section
namespace SP03
open Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def feedback (F : V → V → V) (u : V) (s : ℂ) (z : V) := F (u - s • z) z

theorem uniform_control {n : ℕ} {F : V → V → V} {u : V} {x : Fin n → V}
    {a : Fin n → V → V} {b : Fin n → ℂ → V}
    (h : ∀ i, Branch F u (x i) (a i)) (inj : Function.Injective x)
    (count : ∀ᶠ v in 𝓝 u, Nonempty ({z // F v z = 0} ≃ Fin n))
    (k : ∀ i, Branch (feedback F u) 0 (x i) (b i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ s in 𝓝 (0:ℂ), ∀ z, ‖s • z‖ < ε →
      feedback F u s z = 0 → ∃ i, z = b i s := by
  have all : ∀ᶠ p : ℂ × V in 𝓝 (0,u), ∀ z, F p.2 z = 0 →
      feedback F u p.1 z = 0 → ∃ i, z = b i p.1 := by
    have t : ∀ᶠ p : ℂ × V in 𝓝 (0,u), ∀ i, feedback F u p.1 (a i p.2) = 0 →
        a i p.2 = b i p.1 := by
      apply eventually_all.mpr
      intro i
      have q : Tendsto (fun p : ℂ × V => (p.1,a i p.2)) (𝓝 (0,u)) (𝓝 (0,x i)) := by
        rw [← (h i).1]
        exact (continuous_fst.tendsto ((0:ℂ),u)).prodMk_nhds
          ((h i).2.1.continuousAt.tendsto.comp (continuous_snd.tendsto ((0:ℂ),u)))
      exact q.eventually (k i).2.2.2
    filter_upwards [t,(continuous_snd.tendsto ((0:ℂ),u)).eventually (branches_exhaust h inj count)] with p hp e z f g
    obtain ⟨i,rfl⟩ := e _ f
    exact ⟨i,hp i g⟩
  obtain ⟨S,ns,W,nw,sub⟩ := mem_nhds_prod_iff.mp all
  obtain ⟨ε,pos,small⟩ := Metric.mem_nhds_iff.mp nw
  refine ⟨ε,pos,?_⟩
  filter_upwards [ns] with s hs z near zero
  have v : u - s • z ∈ W := by
    apply small
    simpa [Metric.mem_ball,dist_eq_norm] using near
  exact sub (show (s,u - s • z) ∈ S ×ˢ W from ⟨hs,v⟩) z zero zero

def VertexList (F : V → V → V) (u : V) (n : ℕ) : Prop :=
  ∃ (ε : ℝ) (b : Fin n → ℂ → V), 0 < ε ∧ (∀ i, AnalyticAt ℂ (b i) 0) ∧
    ∀ᶠ s in 𝓝 (0:ℂ), Function.Injective (fun i => b i s) ∧
      ∀ z, (‖s • z‖ < ε ∧ feedback F u s z = 0) ↔ ∃ i, z = b i s

theorem uniform_branches [FiniteDimensional ℂ V] {n : ℕ} {F : V → V → V} {u : V}
    (smooth : ContDiff ℂ ⊤ fun p : V × V => F p.1 p.2)
    (reg : ∀ z, F u z = 0 → RegularAt (F u) z)
    (count : ∀ᶠ v in 𝓝 u, Nonempty ({z // F v z = 0} ≃ Fin n)) :
    VertexList F u n := by
  obtain ⟨e⟩ := count.self_of_nhds
  let x (i) := (e.symm i).val
  have inj : Function.Injective x := Subtype.val_injective.comp e.symm.injective
  have zero (i) : F u (x i) = 0 := (e.symm i).property
  choose a ha using fun i => branch_at smooth (zero i) (reg _ (zero i))
  have sm : ContDiff ℂ ⊤ fun p : ℂ × V => feedback F u p.1 p.2 :=
    smooth.comp (f:=fun p : ℂ × V => (u - p.1 • p.2,p.2)) (by fun_prop)
  have init : feedback F u 0 = F u := by funext z; simp [feedback]
  choose b hb using fun i => branch_at sm
    (by rw [init]; exact zero i : feedback F u 0 (x i) = 0)
    (by rw [init]; exact reg _ (zero i))
  obtain ⟨ε,pos,h⟩ := uniform_control ha inj count hb
  have ne : ∀ᶠ s in 𝓝 (0:ℂ), ∀ i, ‖s • b i s‖ < ε := by
    apply eventually_all.mpr
    intro i
    have t : ContinuousAt (fun s => ‖s • b i s‖) (0:ℂ) :=
      (continuousAt_id.smul (hb i).2.1.continuousAt).norm
    exact t.eventually (gt_mem_nhds (by simpa))
  have eq := eventually_all.mpr fun i => (hb i).2.2.1
  refine ⟨ε,b,pos,fun i => (hb i).2.1,?_⟩
  filter_upwards [branches_separated hb inj,h,ne,eq] with s hi hz hn he
  refine ⟨hi,fun z => ⟨fun c => hz z c.1 c.2,?_⟩⟩
  rintro ⟨i,rfl⟩
  exact ⟨hn i,he i⟩

end SP03
end
