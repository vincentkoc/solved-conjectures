import CunninghamJonesReflectionCertificate

/-! Endpoint certificates for Jones's prime-odd-part parameters. -/
namespace CunninghamChain.JonesEndpointSearch
open Lean Meta Elab Tactic

def parameterEleven : Parameters := ⟨2,683,11,132,12⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem parameter_eleven_certificate :
    Excluded parameterEleven ([2],[683],1398100) := by
  run_tac liftMetaTactic fun g => do
    g.assign (← reflectionCertificate parameterEleven ``parameterEleven 58 ([2],[683],1398100))
    return []

#print axioms parameter_eleven_certificate
end CunninghamChain.JonesEndpointSearch
