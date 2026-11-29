import Mathlib

/-! The scalar dynamics at order 243, checked in the splitting field with
487 elements. -/
namespace Green33ExceptionalOrder
abbrev K := ZMod 487
instance : Fact (Nat.Prime 487) := ⟨by norm_num⟩

def step {R:Type} [Ring R] (x:R) : R := 20-x^2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fixed_scalar (x:K) (e : step^[81] x=x) : step x=x := by
  have all : ∀ a:K,step^[81] a=a → step a=a := by decide +kernel
  exact all x e

#print axioms fixed_scalar
end Green33ExceptionalOrder
