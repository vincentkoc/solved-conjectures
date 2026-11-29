import CunninghamJonesReflectionCertificate

/-! Endpoint certificates for Jones's prime-odd-part parameters. -/
namespace CunninghamChain.JonesEndpointSearch
open Lean Meta Elab Tactic

def parameterNine : Parameters := ⟨2,171,9,90,10⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem parameter_nine_certificate :
    Excluded parameterNine ([2],[171],87380) := by
  run_tac liftMetaTactic fun g => do
    g.assign (← reflectionCertificate parameterNine ``parameterNine 49 ([2],[171],87380))
    return []

#print axioms parameter_nine_certificate
end CunninghamChain.JonesEndpointSearch
