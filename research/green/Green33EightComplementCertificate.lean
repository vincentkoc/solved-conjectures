import Mathlib

/-! A four-element two-basis modulo eight needs at least three translates to cover. -/
namespace Green33MixedKernel
open Finset
open scoped Pointwise

theorem eight_cost : ∀ B C : Finset (ZMod 8),
    B.card=4 → C.card=2 → B+B=univ → B+C≠univ := by decide +kernel

#print axioms eight_cost
end Green33MixedKernel
