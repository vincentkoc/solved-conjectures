import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Relrank
import Mathlib.Tactic

/-! Bound a common field degree by applying the compositum bound
over that field and multiplying through the tower identities. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open IntermediateField Module

theorem common_degree_bound {K L : Type*} [Field K] [Field L] [Algebra K L]
    {D A B : IntermediateField K L} (ha : D≤A) (hb : D≤B) :
    finrank K D*finrank K ↥(A⊔B)≤finrank K A*finrank K B := by
  have big : D≤A⊔B := ha.trans le_sup_left
  have bound := IntermediateField.finrank_sup_le (extendScalars ha) (extendScalars hb)
  rw [IntermediateField.extendScalars_sup,←relfinrank_eq_finrank_of_le big,
    ←relfinrank_eq_finrank_of_le ha,←relfinrank_eq_finrank_of_le hb] at bound
  rw [←finrank_bot_mul_relfinrank big,←finrank_bot_mul_relfinrank ha,←finrank_bot_mul_relfinrank hb]
  calc _ = (finrank K D)^2*D.relfinrank (A⊔B) := by ring
       _ ≤ (finrank K D)^2*(D.relfinrank A*D.relfinrank B) := Nat.mul_le_mul_left _ bound
       _ = _ := by ring

#print axioms common_degree_bound
end CunninghamChain.JonesFactorCounting.TameFields
