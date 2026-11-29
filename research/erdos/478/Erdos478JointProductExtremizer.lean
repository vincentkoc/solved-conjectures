import Erdos478SimultaneousProductBounds

/-! # A prime field attaining the joint mixed-product bound -/
namespace Erdos478.SignedProducts.JointExamples

open Finset
local instance : Fact (Nat.Prime 2003) := ⟨by norm_num⟩

/-- Three even pairs, three odd pairs and two complete signed inverse orbits. -/
private def E : Finset (ZMod 2003) := {2,3,5,17,19,707,738,801,1001,1265,1296,1335,1984,1986}
private def O : Finset (ZMod 2003) := {7,11,13,17,19,707,738,1265,1296,1717,1821,1849,1984,1986}

attribute [local instance 2000] Finset.decidableDforallFinset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem attained_2003 : ∃ A B : Finset (ZMod 2003), Reflected A B ∧
    (∀ x∈A∪B,-x≠x) ∧ (A∪B).card=20 ∧ (products A B).card=150 ∧ (signs (products A B)).card=186 := by
  refine ⟨E,O,⟨?_,?_⟩,?_,?_,?_,?_⟩ <;> decide +kernel

#print axioms attained_2003
end Erdos478.SignedProducts.JointExamples
