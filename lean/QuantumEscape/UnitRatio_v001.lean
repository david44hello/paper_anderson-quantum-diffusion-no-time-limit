-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import QuantumEscape.EveryDamping_v001
@[expose] public section
/- the case kappa = 1 of the every-damping library, in the old notation
   At kappa = 1 the damping `eta`, the height of the last stage and the stage scales are the old ones. -/
open AndersonAC.AgentS78 AndersonAC.S78
noncomputable section
set_option autoImplicit false
namespace IV
attribute [local instance] AndersonAC.S78.unitRatio

theorem eta_unit (l : ℝ) (m : ℕ) : eta l m = u l / 4 ^ m := by
  unfold eta
  rw [show (Ratio.kappa : ℝ) = 1 from rfl, one_mul]

theorem damp_unit (m : ℕ) (v : ℝ) : dampHeight m v = OAI.Anderson.scaleHeight m v := by
  unfold dampHeight OAI.Anderson.scaleHeight
  rw [show (Ratio.kappa : ℝ) = 1 from rfl, one_mul]

theorem stage_unit (v : ℝ) (j m : ℕ) : stageScale v j m = v / 4 ^ j + v / 4 ^ m := by
  unfold stageScale
  rw [show (Ratio.kappa : ℝ) = 1 from rfl, one_mul]

end IV
