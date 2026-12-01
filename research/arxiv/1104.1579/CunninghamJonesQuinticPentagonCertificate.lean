import CunninghamJonesQuinticRootExpression

/-! The quartic root expression satisfies the specialized integral sextic. -/
namespace CunninghamChain.QuinticRunge

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
theorem pentagon_remainder : od.zeroTest (atTwo od [[[shiftAt oa ar]]] thetaR resolventData)=true := by
  decide +kernel

#print axioms pentagon_remainder
end CunninghamChain.QuinticRunge
