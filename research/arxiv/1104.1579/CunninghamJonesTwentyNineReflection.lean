import CunninghamJonesCheckedReflection

/-! Reflected factor certificate for Jones's parameter 29. -/
namespace CunninghamChain.JonesEndpointSearch
open Lean Meta Elab Tactic

def parameterTwentyNine : Parameters := ⟨2,178956971,29,870,30⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem parameter_twenty_nine_certificate :
    Excluded parameterTwentyNine ([2],[178956971],96076792050570580) := by
  run_tac liftMetaTactic fun g => do
    g.assign (← checkedReflection parameterTwentyNine ``parameterTwentyNine 104
      ([2],[178956971],96076792050570580))
    return []

#print axioms parameter_twenty_nine_certificate
end CunninghamChain.JonesEndpointSearch
