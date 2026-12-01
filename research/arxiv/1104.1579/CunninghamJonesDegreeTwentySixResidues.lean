import CunninghamJonesQuadraticRemainderTest

/-! Local conditions on the constant of a degree-26 polynomial with a quadratic divisor. -/
namespace CunninghamChain.JonesQuadraticTrace
open JonesDegreeTests

def allows (p mask : ℕ) [NeZero p] (u v : ZMod p) : Bool :=
  let g := geometricPair u v 26
  decide (g.1+u*g.2 ≠ 0) || mask.testBit (-v*g.2).val

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem allowed_7 : ∀ u v : ZMod 7, allows 7 55 u v = true := by decide +kernel

theorem allowed_13 : ∀ u v : ZMod 13, allows 13 8131 u v = true := by decide +kernel

theorem allowed_17 : ∀ u v : ZMod 17, allows 17 124323 u v = true := by decide +kernel

theorem allowed_19 : ∀ u v : ZMod 19, allows 19 284867 u v = true := by decide +kernel

theorem allowed_23 : ∀ u v : ZMod 23, allows 23 6271563 u v = true := by decide +kernel

theorem allowed_29 : ∀ u v : ZMod 29, allows 29 67445003 u v = true := by decide +kernel

theorem allowed_31 : ∀ u v : ZMod 31, allows 31 1467698763 u v = true := by decide +kernel

theorem allowed_37 : ∀ u v : ZMod 37, allows 37 44847798375 u v = true := by decide +kernel

theorem allowed_43 : ∀ u v : ZMod 43, allows 43 5073409661551 u v = true := by decide +kernel

theorem allowed_47 : ∀ u v : ZMod 47, allows 47 137553297304695 u v = true := by decide +kernel

theorem allowed_53 : ∀ u v : ZMod 53, allows 53 4649306799934287 u v = true := by decide +kernel

theorem allowed_59 : ∀ u v : ZMod 59, allows 59 148381892931485515 u v = true := by decide +kernel

#print axioms allowed_59
end CunninghamChain.JonesQuadraticTrace
