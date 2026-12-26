module
public import SP03.SymCompressFrame

/-! An explicit orbit chart for the marked prime-field sample. The checked
inverse reconstructs the moving part of every coordinate, modulo the span
of the eleven invariant variables. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Marked
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place SymRank
open _root_.SP03.SymmetricCut.Compressed.Pencil

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def coord (i : Fin 64) : M₀ →ₗ[k] k where
  toFun Y := ∑ s, Y (pixel s).1 (pixel s).2 * SymHidden.padded 64 SymHidden.Data.chartInv s i
  map_add' u v := by simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a y := by simp only [Matrix.smul_apply,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]

theorem dual (i j : Fin 64) : coord j (frame i) = if i=j then 1 else 0 := by
  simp only [coord,LinearMap.coe_mk,AddHom.coe_mk,frame_ok,← Matrix.mul_apply,
    SymHidden.chart_inverse,Matrix.one_apply]

def projection : M₀ →ₗ[k] (Reduced 4 → k) := LinearMap.pi fun r => coord (bottom r)
def inclusion : (Reduced 4 → k) →ₗ[k] M₀ where
  toFun u := ∑ r, u r • selectMat r
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.smul_sum,smul_smul]

theorem section_right : projection.comp inclusion = LinearMap.id := by
  apply LinearMap.ext
  intro u
  funext i
  have b : Function.Injective bottom := by
    intro a z h
    have t := congrArg Fin.val h
    simp [bottom] at t
    exact Fin.ext t
  change coord (bottom i) (∑ j, u j • selectMat j) = u i
  simp only [map_sum,map_smul,← frame_bottom,dual,b.eq_iff,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp

theorem orbit_independent : LinearIndependent k orbit := by
  rw [Fintype.linearIndependent_iff]
  intro a h j
  have t := congrArg (coord (top j)) h
  have b : Function.Injective top := fun i j e => by
    have h := congrArg Fin.val e
    exact Fin.ext h
  simp only [map_sum,map_smul,← frame_top,dual,b.eq_iff,smul_eq_mul,mul_ite,mul_one,mul_zero,
    map_zero] at t
  simpa using t

theorem orbit_zero (r : Reduced 4) : projection (orbit r) = 0 := by
  funext j
  change coord (bottom j) (orbit r) = 0
  have n : top r ≠ bottom j := by
    intro h
    have t := congrArg Fin.val h
    simp only [top,bottom] at t
    omega
  rw [← frame_top,dual,ite_eq_right n]

theorem kernel_eq : projection.ker = (Compress.move d).range := by
  let L := Submodule.span k (Set.range orbit)
  have span₁ : L ≤ projection.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨r,rfl⟩; exact orbit_zero r)
  have span₂ : L ≤ (Compress.move d).range :=
    Submodule.span_le.mpr (by rintro _ ⟨r,rfl⟩; exact orbit_mem r)
  have n : finrank k L = 32 :=
    (finrank_span_eq_card orbit_independent).trans (Fintype.card_fin _)
  have a : Function.Surjective projection :=
    fun v => ⟨inclusion v,LinearMap.congr_fun section_right v⟩
  have e := projection.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr a,finrank_top] at e
  have w : finrank k M₀ = 64 := by simp [M₀,Mat,Idx,Module.finrank_matrix]
  have u : finrank k (Reduced 4 → k) = 32 := by simp [Reduced]
  have v : finrank k (Gen 4 k) = 32 := by simp [Gen,Block,finrank_prod,Module.finrank_matrix]
  have i : L = projection.ker := Submodule.eq_of_le_of_finrank_le span₁ (by omega)
  have j : L = (Compress.move d).range := Submodule.eq_of_le_of_finrank_le span₂
    ((LinearMap.finrank_range_le _).trans (v.trans n.symm).le)
  exact i.symm.trans j

def chart : Chart (data sample) where
  project := projection
  sectionMap := inclusion
  right := section_right
  kernel := kernel_eq

theorem section_ok : sectionOK chart := by
  intro r
  have v : inclusion (Pi.single r 1) = selectMat r := by
    simp [inclusion,Pi.single_apply,ite_smul]
  change cls (data sample) (chart.expand (X r)) = _
  rw [Chart.expand,aeval_X,show chart.sectionMap = inclusion from rfl,v,select_form]

theorem proj_single (s : Fin 64) (r : Reduced 4) :
    chart.project (Matrix.single (pixel s).1 (pixel s).2 1) r =
      (SymHidden.digit (SymHidden.row SymHidden.Data.chartInv s.val) (32+r.val) : k) := by
  change coord (bottom r) (Matrix.single (pixel s).1 (pixel s).2 1) = _
  simp only [coord,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_eq_single s]
  · rw [Matrix.single_apply_same,one_mul]; rfl
  · intro i _ h
    have n : ¬((pixel s).1 = (pixel i).1 ∧ (pixel s).2 = (pixel i).2) :=
      fun t => h (pixel_inj (Prod.ext t.1 t.2)).symm
    rw [Matrix.single_apply,ite_eq_right n,zero_mul]
  exact fun h => (h (Finset.mem_univ _)).elim

def splitIndex : Fin 11 ⊕ Fin 21 ≃ Reduced 4 :=
  Equiv.ofBijective (Sum.elim anchor moving) (by
    have h : ∀ i j, Sum.elim anchor moving i = Sum.elim anchor moving j → i = j := by
      decide +kernel
    refine ⟨fun i j => h i j,fun r => ?_⟩
    rcases partition r with ⟨i,rfl⟩|⟨a,rfl⟩
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr a,rfl⟩)

def reconstruct (s : Fin 64) : Residue.Alg sample :=
  ∑ a : Fin 21, (SymHidden.read (SymHidden.row SymHidden.Data.frame a.val) s.val : k) •
    movingVars chart a

theorem reconstruct_diff (s : Fin 64) :
    cls (data sample) (X (pixel s)) - reconstruct s ∈
      Submodule.span k (Set.range (fixedVars chart)) := by
  let f (r : Reduced 4) := chart.project (Matrix.single (pixel s).1 (pixel s).2 1) r •
      letter (Residue.read chart) r
  have e : cls (data sample) (X (pixel s)) = ∑ r, f r := by
    rw [← Residue.read_shrink chart two,Chart.shrink,aeval_X]
    simp only [Chart.line,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,f,letter]
  have m : ∑ a : Fin 21, f (splitIndex (.inr a)) = reconstruct s := by
    apply Finset.sum_congr rfl
    intro a _
    change f (moving a) = _
    have b : 32 + (moving a).val = SymHidden.movingColumn a.val := by
      simp only [moving,SymHidden.movingColumn]; omega
    unfold f
    rw [proj_single,b,SymHidden.frame_ok a.isLt s.isLt]
    rfl
  rw [e,← splitIndex.sum_comp f,Fintype.sum_sum_type,m,add_sub_cancel_right]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i,rfl⟩)

#print axioms section_ok
#print axioms proj_single
#print axioms reconstruct_diff

end SP03.SymmetricCut.Compressed.Marked
end
