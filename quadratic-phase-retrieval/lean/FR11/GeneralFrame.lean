module

public import FR11.GeneralBoundary
public import FR11.Completion

/-! # Nine measurements on four complex coordinates would produce a frame. -/

@[expose] public section

noncomputable section

namespace FR11.Cart

theorem frame_of_retrieves (h : Feasible ℂ 4 9) : Nonempty Frame := by
  obtain ⟨A, hA, hr⟩ := h
  have hi := columns_injective hA hr
  obtain ⟨N, hn, ho, hu⟩ := complete (columns A) (columns_smooth A) hi
  exact frame_from_columns hi N hn ho hu

#print axioms frame_of_retrieves

end FR11.Cart
