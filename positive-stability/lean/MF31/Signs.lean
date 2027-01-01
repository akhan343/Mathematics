module

public import MF31.Grid

@[expose] public section
namespace MF31.Cube
noncomputable section
open Function
open CharTwo
variable {m : ℕ}

def pick (v : (Point m)) : (Axis m) := Classical.epsilon (fun i => v i ≠ 0)
def sign (i : (Axis m)) (v : (Point m)) : Bit :=
  if 0 < v i then 1 else if v i < 0 then 0 else if 0 < v (pick v) then 1 else 0
theorem sign_neg (i : (Axis m)) {v : (Point m)} (hv : v ≠ 0) : sign i (-v) = 1 + sign i v := by
  have he : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hp : v (pick v) ≠ 0 := Classical.epsilon_spec he
  have eq : pick (-v) = pick v := by simp [pick]
  simp only [sign,Pi.neg_apply,eq]
  split_ifs <;> grind

def idx (m : ℕ) (n : ℕ) : (Axis m) := ⟨n%(m+2), Nat.mod_lt n (by omega)⟩
def co (F : (Point m) → (Point m)) : ℕ → (Co m)
  | 0 => fun c => sign 0 (F (ctr c))
  | k+1 => fun c => sign (idx m (k+1)) (F (ctr c)) * D (co F k) c

variable {F : (Point m) → (Point m)} {c : (Cell m)}

theorem flip_step (h : Witness F) (k : ℕ) (hc : Inside c) (hy : Wall Y c) :
    D (co F k) (flipC c) = D (co F k) c ∧
    co F k (flipC c) + co F k c = if k = 0 then 1 else D (co F (k-1)) c := by
  induction k generalizing c with
  | zero =>
    have eq (u : (Cell m)) (hu : Inside u) (hw : Wall Y u) :
        (co F 0 ∘ flipC) u + co F 0 u = 1 := by
      simp only [comp_apply, co]; rw [ctr_flip,h.odd _ (ctr_mem hu) hw.ctr_eq,
        sign_neg _ (h.nz _ (ctr_mem hu)),add_assoc, CharTwo.add_self_eq_zero, add_zero]
    refine ⟨?_,eq c hc hy⟩
    have he := D_plus (c:=c) (f:=co F 0 ∘ flipC) (g:=co F 0) (k:=fun _ => 1)
      fun i b hb => eq _ (hc.cut (.inl hb) i) (hy.cut hc (.inl hb) i)
    rw [D_flip, D_const] at he
    grind
  | succ k ih =>
    have eq (u : (Cell m)) (hu : Inside u) (hw : Wall Y u) :
        (co F (k+1) ∘ flipC) u + co F (k+1) u = D (co F k) u := by
      simp only [comp_apply, co]; rw [ctr_flip,h.odd _ (ctr_mem hu) hw.ctr_eq,
        sign_neg _ (h.nz _ (ctr_mem hu)),(ih hu hw).1,add_mul,one_mul,
        add_assoc,CharTwo.add_self_eq_zero,add_zero]
    refine ⟨?_, by simpa using eq c hc hy⟩
    have he := D_plus (c:=c) (f:=co F (k+1) ∘ flipC) (g:=co F (k+1)) (k:=D (co F k))
      fun i b hb => eq _ (hc.cut (.inl hb) i) (hy.cut hc (.inl hb) i)
    rw [D_flip, DD] at he
    grind

theorem opposed (h : Witness F) (n k : ℕ) (hc : Inside c) (hy : Wall Y c) :
    mesh n (co F (k+1)) (flipC c) + mesh n (co F (k+1)) c = D (mesh n (co F k)) c := by
  have hh := mesh_preserve (Q := fun u => Inside u ∧ Wall Y u)
    (fun _ hu i _ hb => ⟨hu.1.cut (.inr hb) i,hu.2.cut hu.1 (.inr hb) i⟩)
    (f := co F (k+1) ∘ flipC + co F (k+1)) (g:=D (co F k))
    (fun u hu => by simpa using (flip_step h (k+1) hu.1 hu.2).2) n c ⟨hc,hy⟩
  rw [mesh_plus, mesh_flip, ← D_mesh] at hh
  exact hh

theorem flat (hc : Inside c) (j k : ℕ) (hj : j ≤ k) (x : Bit)
    (hf : ∀ p, InCell p c → sign (idx m j) (F p) = x) : D (co F k) c = 0 := by
  have sub (i : (Axis m)) (b : Seg → Seg) (hb : Face b) (p : (Point m))
      (hp : InCell p (tr i b c)) : InCell p c := by
    intro a
    obtain ⟨l,_,r⟩ := part_tr hc (.inl hb) i a
    exact ⟨l.trans (hp a).1,(hp a).2.trans r⟩
  induction k generalizing c with
  | zero =>
    have : j = 0 := by omega
    subst j
    refine (on_faces (g:=fun _ => x) ?_).trans (D_const x c)
    exact fun i b hb => hf _ (sub i b hb _ (ctr_in (hc.cut (.inl hb) i)))
  | succ k ih =>
    rcases hj.eq_or_lt with rfl|hlt
    · have e := on_faces (c:=c) (f:=co F (k+1)) (g:=fun u => x * D (co F k) u)
        (fun i b hb => by simp only [co]; rw [hf _ (sub i b hb _ (ctr_in (hc.cut (.inl hb) i)))])
      rw [e]
      have fact (u : (Co m)) : D (fun t => x * u t) c = x * D u c := by
        simp only [D,d,Finset.mul_sum,mul_add]
      rw [fact,DD,mul_zero]
    · apply D_zero
      intro i b hb
      simp only [co]; rw [ih (hc.cut (.inl hb) i) (by omega) (fun p hp => hf _ (sub i b hb p hp))
        (fun a g hg p hp l => by
          obtain ⟨s,_,t⟩ := part_tr (hc.cut (.inl hb) i) (.inl hg) a l
          exact ⟨s.trans (hp l).1,(hp l).2.trans t⟩),mul_zero]

end
end MF31.Cube
