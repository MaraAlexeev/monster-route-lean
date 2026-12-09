import SpinAdjoint
import OrdinaryCompact

namespace MonsterRoute.AxisClass
noncomputable section
open VOA VOA.Moonshine VOA.Moonshine.AutMonster VOA.Moonshine.InvForm
open Spin VOA.IntegralLattice
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

/-- Both independently checked conjugations, with the actual invariant forms. -/
def compact : Spin.Compact where
  J := Ubar
  twice := Ubar_twice
  vacuum := Ubar_vacuum
  conformal := Ubar_conformal
  charge := Ubar_frameX0
  action := Ubar_action
  ureal := Ubar_form
  upos := Upositive
  ufix := Ubar_untwisted
  wreal := by
    exact Spin.real_structure (M := ↥TP) TPForm Spin.Wbar TPForm_symm Spin.Wbar_twice Spin.positive

#print axioms compact
end
end MonsterRoute.AxisClass
