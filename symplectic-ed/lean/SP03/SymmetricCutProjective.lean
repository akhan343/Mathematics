module
public import SP03.SymmetricCutTable

/-! The projective test for two symmetric directions, over the residue field and over ℂ. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open Matrix PrimeFiber PrimeLift
set_option maxRecDepth 16000

def covers (r : Row) := r.all fun a =>
  (List.range 52).any fun k => decide (lookup tab (goal k)=(a.1,a.1,a.1,a.1))

set_option maxHeartbeats 40000000 in
theorem fourth_ok : (List.range 52).all attempt=true := by decide +kernel

theorem cover_ok : (List.range 64).all (fun k => covers (basis k))=true := by decide +kernel

theorem vanished {K : Type} [Field K] [CharP K p] {Y : Mat 4 K}
    (h : Cone diagonalSet (liftZ witness K) Y) (m : marks Y) : Y = 0 := by
  let v := fun i => read Y (free i)
  have a := reconstruct basis free ids multipliers basis_ok h m
  have b := rows_good catalog (equations (v:=v) h basis a) forms_ok slots_ok
  have e (r : Row) (hr : covers r=true) : val v r=0 := by
    induction r with
    | nil => rfl
    | cons u r ih =>
      simp only [covers,List.all_cons,Bool.and_eq_true] at hr
      obtain ⟨t,w⟩ := hr
      obtain ⟨k,hk,hg⟩ := List.any_eq_true.mp t
      have z := checked (l:=table) b [(goal k,1)] 946 (combo k) (List.all_eq_true.mp fourth_ok k hk)
      have g : v u.1 * v u.1 * (v u.1 * v u.1)=0 := by
        simpa only [val,Nat.cast_one,one_mul,add_zero,mon,of_decide_eq_true hg,eval4] using z
      have n : v u.1=0 := by simpa only [mul_eq_zero,or_self] using g
      rw [val,ih w,n,mul_zero,add_zero]
  ext i j
  have w : index i j < 64 := small false i j
  have f : val v (basis (index i j))=Y i j := (a _ w).trans (pixel Y false i j)
  exact f.symm.trans (e _ (List.all_eq_true.mp cover_ok _ (List.mem_range.mpr w)))

theorem marks_map {K L : Type} [CommRing K] [CommRing L] {Y : Mat 4 K}
    (f : K →+* L) (m : marks Y) : marks (f.mapMatrix Y) :=
  ⟨(map_add f _ _).symm.trans ((congrArg f m.1).trans (map_zero f)),
   (map_add f _ _).symm.trans ((congrArg f m.2).trans (map_zero f))⟩

theorem clear {Y : ComplexMat 4} (c : central 0 Y)
    (a : Orth (liftZ witness ℂ) Y) (b : Orth (liftZ witness ℂ)ᵀ Yᵀ)
    (z : ∀ i, Y i i=0) (m : marks Y) : Y=0 := by
  let : Fact (Nat.Prime p) := ⟨by norm_num [p]⟩
  let := characteristic p
  obtain ⟨f⟩ := complex_iso p
  have y : Cone diagonalSet (liftZ witness ℂ) Y :=
    from_direction c a b (fun i j h => by change i=j at h; subst j; exact z i)
  have g := y.map f.symm.toRingHom
  rw [lift_map] at g
  have n := marks_map f.symm.toRingHom m
  by_contra bad
  have ne : f.symm.toRingHom.mapMatrix Y ≠ 0 :=
    fun e => bad (Matrix.map_injective f.symm.injective
      (e.trans (map_zero f.symm.toRingHom.mapMatrix).symm))
  obtain ⟨i,j,H,u,w,e⟩ := PrimeFiber.normalize ne
  rw [e] at g n
  have h : Cone diagonalSet (liftZ witness (O p)) H :=
    reflect (inc p) Subtype.val_injective (by rw [lift_map]; exact descaling u g)
  have r : marks H := by
    unfold marks at n ⊢
    simp only [Matrix.smul_apply,smul_eq_mul,← mul_add,mul_eq_zero,
      RingHom.mapMatrix_apply,Matrix.map_apply,← map_add] at n
    exact ⟨Subtype.val_injective ((n.1.resolve_left u).trans (map_zero (inc p)).symm),
      Subtype.val_injective ((n.2.resolve_left u).trans (map_zero (inc p)).symm)⟩
  have v := h.map (red p)
  rw [lift_map] at v
  have q : red p (H i j) = 0 :=
    congrArg (fun B => B i j) (vanished v (marks_map (red p) r))
  rw [w,map_one] at q
  exact one_ne_zero q

#print axioms clear
end SP03.Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
