import CunninghamJonesReflectionCertificate

/-! Endpoint certificates for Jones's prime-odd-part parameters. -/
namespace CunninghamChain.JonesEndpointSearch
open Lean Meta Elab Tactic

def parameterThirteen : Parameters := ⟨2,2731,13,182,14⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem parameter_thirteen_certificate :
    Excluded parameterThirteen ([2],[2731],22369620) := by
  run_tac liftMetaTactic fun g => do
    g.assign (← reflectionCertificate parameterThirteen ``parameterThirteen 56 ([2],[2731],22369620))
    return []

#print axioms parameter_thirteen_certificate
end CunninghamChain.JonesEndpointSearch
