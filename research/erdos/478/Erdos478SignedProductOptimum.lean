import Erdos478WeightedProductSupport

/-! # A sharp bound on mixed products together with their negatives -/
namespace Erdos478.WeightedProducts

open Finset SignedProducts
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem signed_core_bound {E O : Finset K} (h : Reflected E O) (free : ∀ x∈E∪O,-x≠x) :
    7*(core (signs (products E O))).card ≤ 4*((E∪O).card)^2 := by
  have b := weighted_low h free (show (0:ℝ) ≤ 0 by norm_num) (show (0:ℝ) ≤ 2 by norm_num)
  have r : 7*((core (signs (products E O))).card:ℝ) ≤ 4*((E∪O).card:ℝ)^2 := by linarith only [b]
  exact_mod_cast r

theorem signed_bound {E O : Finset K} (h : Reflected E O) (free : ∀ x∈E∪O,-x≠x) :
    7*(signs (products E O)).card ≤ 4*((E∪O).card)^2+14 := by
  let S := signs (products E O)
  have inc : S⊆core S∪{1,-1} := by intro x hx;by_cases a : x∈({1,-1}:Finset K) <;> simp_all [core]
  have small : ({1,-1}:Finset K).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have sz := (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left small _))
  have b := signed_core_bound h free
  change 7*(core S).card ≤ _ at b
  change 7*S.card ≤ _
  omega

attribute [local instance 2000] Finset.decidableDforallFinset Finset.decidableDExistsFinset

local instance : Fact (Nat.Prime 67) := ⟨by decide⟩

theorem signed_equality_67 : ∃ E O : Finset (ZMod 67), Reflected E O ∧ (∀ x∈E∪O,-x≠x) ∧
    (E∪O).card=7 ∧ (products E O).card=16 ∧ (signs (products E O)).card=30 := by
  let E : Finset (ZMod 67) := {2,5,33,40}
  let O : Finset (ZMod 67) := {3,5,27,45}
  refine ⟨E,O,⟨?_,?_⟩,?_,?_,?_,?_⟩ <;> decide +kernel

#print axioms signed_bound
#print axioms signed_equality_67
end Erdos478.WeightedProducts
