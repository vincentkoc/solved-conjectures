import Erdos478ReflectedProductStability

/-! # Two finite prime fields attaining the mixed-product inequality -/
namespace Erdos478.SignedProducts.Examples

open Finset

section
local instance : Fact (Nat.Prime 67) := ⟨by decide⟩

private def E67 : Finset (ZMod 67) := {2,5,27,33,40,62}
private def O67 : Finset (ZMod 67) := {3,5,27,40,45,62}

theorem attained_67 : ∃ E O : Finset (ZMod 67), Reflected E O ∧
    (∀ x ∈ E∪O, -x ≠ x) ∧ (E∪O).card = 8 ∧ (products E O).card = 26 := by
  refine ⟨E67,O67,⟨?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel

#print axioms attained_67
end

section
local instance : Fact (Nat.Prime 269) := ⟨by norm_num⟩

private def E269 : Finset (ZMod 269) := {2,3,11,13,49,62,134,179,207,220,256,258}
private def O269 : Finset (ZMod 269) := {5,7,11,13,49,54,62,77,207,220,256,258}

theorem attained_269 : ∃ E O : Finset (ZMod 269), Reflected E O ∧
    (∀ x ∈ E∪O, -x ≠ x) ∧ (E∪O).card = 16 ∧ (products E O).card = 98 := by
  refine ⟨E269,O269,⟨?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel

#print axioms attained_269
end
end Erdos478.SignedProducts.Examples
