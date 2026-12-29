module
public import TR31.Forest
public import TR31.NodeSplit
public import TR31.NodePrefix
public import TR31.NodePromote

/-! # Geometric and stationary rules used by the finite forest checker -/
@[expose] public section
namespace TR31.Forest

theorem rules : Rules where
  valid := Node.valid_sound
  stationary := Node.prefix
  numeric := Node.numeric_sound
  split := Node.split
  dual := Node.Independent.dual

theorem extra : Extra Node.promoteCheck where
  promote := Node.promote

#print axioms rules
#print axioms extra
end TR31.Forest
