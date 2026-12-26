module
public import SP03.SymHiddenComplete

/-! The homogeneous row calculation works in just character 26. Here the
actual three involutions on the marked quotient are diagonalized on all
the chart words, so reductions of sorted words in that character suffice. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open Series.Gauge.Plane.Pole.Compress MvPolynomial
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 2400000

abbrev Var := Reduced 4
abbrev Alg := Residue.Alg sample
abbrev S := Residue.S k
abbrev q := Residue.read Marked.chart
abbrev π := Residue.P sample two
abbrev g := Marked.fixedVars Marked.chart
abbrev U₅ := U Marked.chart

def tauBit (r : Var) := decide (8 ≤ r.val ∧ r.val % 2 = 1)
def muBit (r : Var) := (Marked.left r).isLeft ^^ (Marked.right r).isLeft

theorem tau_rule (r : Var) : Residue.tau sample two (letter q r) =
    if tauBit r then -letter q r else letter q r := by
  have d : ∀ i : Var, i.val < 8 → Marked.left i = Marked.right i := by decide +kernel
  rw [Marked.section_ok r]
  change Place.cls (data sample) (Place.tr k (Marked.selector k r)) = _
  unfold Marked.selector tauBit
  dsimp only
  by_cases h : r.val < 8
  · rw [ite_eq_left h,d r h,Place.tr,aeval_X,ite_eq_right (by simp [Nat.not_le.mpr h])]
  rw [ite_eq_right h]
  by_cases b : r.val%2=0
  · rw [ite_eq_left b,Place.tr,map_add,aeval_X,aeval_X,add_comm,ite_eq_right (by simp [b])]
  rw [ite_eq_right b,Place.tr,map_sub,aeval_X,aeval_X,ite_eq_left (by
      exact decide_eq_true (by omega)),← neg_sub,map_neg]

theorem mu_x (i j : Idx 4) :
    Place.flip (Triple.parity k) (X (i,j)) =
      if (i.isLeft ^^ j.isLeft) then -X (i,j) else X (i,j) := by
  rw [Place.flip,aeval_X]
  cases i <;> cases j <;> simp [Triple.parity]

theorem mu_rule (r : Var) : Residue.mu sample (letter q r) =
    if muBit r then -letter q r else letter q r := by
  rw [Marked.section_ok r]
  change Place.cls (data sample) (Place.flip (Triple.parity k) (Marked.selector k r)) = _
  unfold Marked.selector
  simp only [apply_ite (Place.flip (Triple.parity k)),map_add,map_sub,mu_x]
  rw [Bool.xor_comm (Marked.right r).isLeft,← muBit]
  cases h : muBit r <;> split_ifs <;> simp_all <;> abel

def odd (b : Var → Bool) : List Var → Bool
  | [] => false
  | i::l => b i ^^ odd b l

def jointWord (l : List Var) := odd Marked.sign l && odd tauBit l && odd muBit l

theorem action (f : Alg →ₐ[k] Alg) (b : Var → Bool)
    (a : ∀ i, f (letter q i) = if b i then -letter q i else letter q i) (l : List Var) :
    f (prod q l) = if odd b l then -prod q l else prod q l := by
  induction l with
  | nil => simp [odd,prod]
  | cons i l ih =>
    rw [prod_cons,map_mul,a,ih,odd]
    cases b i <;> cases odd b l <;> simp <;> ring

theorem kill (l : List Var) (h : jointWord l ≠ true) : π (prod q l) = 0 := by
  have a := action (Residue.sigma sample) Marked.sign
    (Marked.sign_rule Marked.chart Marked.section_ok) l
  have b := action (Residue.tau sample two) tauBit tau_rule l
  have c := action (Residue.mu sample) muBit mu_rule l
  unfold π Residue.P
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    AlgHom.toLinearMap_apply,map_sub,a,b,c]
  simp only [jointWord] at h
  cases ha : odd Marked.sign l <;> cases hb : odd tauBit l <;>
    cases hc : odd muBit l <;> simp [ha,hb,hc] at h ⊢ <;> simp [b,c,hb,hc]
  abel

def word (l : List Var) : S := (l.map X).prod

def image : S →ₗ[k] Alg := π.comp q.toLinearMap

theorem word_read (l : List Var) : q (word l) = prod q l := by
  induction l with
  | nil => simp [word,prod]
  | cons i l ih =>
    rw [show word (i::l) = X i * word l from rfl,map_mul,ih]
    rfl

theorem sector_le (d : ℕ) (V : Submodule k Alg)
    (h : ∀ l : List Var, l.Pairwise (· ≤ ·) → l.length ≤ d → jointWord l = true →
      image (word l) ∈ V) : Residue.sector Marked.chart two d ≤ V := by
  change (F q d).map π ≤ V
  rw [Submodule.map_le_iff_le_comap]
  apply list_span
  intro l hl
  let t := l.mergeSort
  have perm : t.Perm l := List.mergeSort_perm l _
  have a : t.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) l
  have v : prod q l = prod q t := (perm.map _).prod_eq.symm
  change π (prod q l) ∈ V
  rw [v]
  by_cases b : jointWord t = true
  · rw [← word_read]
    exact h t a (perm.length_eq.le.trans hl) b
  rw [kill t b]
  exact V.zero_mem

theorem step_sector : step g U₅ ≤ Residue.sector Marked.chart two 6 := by
  apply piece_step
  · intro i
    exact ⟨_,Window.var_mem (Marked.anchor i),rfl⟩
  intro i v
  exact Residue.P_fixed two _ (Marked.anchor_ok Marked.chart two Marked.section_ok i) v

#print axioms sector_le
#print axioms step_sector
end SP03.SymAffine
end
