import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic

/-! Counts of additive and field automorphisms of finite binary fields. -/

namespace Erdos722.FoldedSystems
open Finset
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def binaryAddLinear [Algebra (ZMod 2) K] : (K ≃+ K) ≃ (K ≃ₗ[ZMod 2] K) where
  toFun e := { e with
    map_smul' := fun c x ↦ by
      have bits : ∀ c : ZMod 2,c=0 ∨ c=1 := by decide
      rcases bits c with rfl|rfl <;> simp }
  invFun e := e.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl

def binaryRingAlgebra [Algebra (ZMod 2) K] : (K ≃+* K) ≃ (K ≃ₐ[ZMod 2] K) where
  toFun e := { e with
    commutes' := fun c ↦ by
      have bits : ∀ c : ZMod 2,c=0 ∨ c=1 := by decide
      rcases bits c with rfl|rfl <;> simp }
  invFun e := e.toRingEquiv
  left_inv _ := rfl
  right_inv _ := rfl

theorem add_aut_count [CharP K 2] {d : ℕ} (size : Fintype.card K=2^d) :
    Nat.card (K ≃+ K)=∏ i : Fin d,(2^d-2^i.val) := by
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  have dim : Module.finrank (ZMod 2) K=d :=
    Nat.pow_right_injective (by decide : 2≤2) ((FiniteField.pow_finrank_eq_card 2 K).trans size)
  let basis := Module.finBasisOfFinrankEq (ZMod 2) K dim
  let iso := (Matrix.GeneralLinearGroup.toLin' basis).trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  rw [Nat.card_congr (binaryAddLinear (K:=K)),←Nat.card_congr iso.toEquiv,Matrix.card_GL_field,ZMod.card]

theorem field_aut_count [CharP K 2] {d : ℕ} (size : Fintype.card K=2^d) : Nat.card (K ≃+* K)=d := by
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  rw [Nat.card_congr (binaryRingAlgebra (K:=K)),IsGalois.card_aut_eq_finrank]
  exact Nat.pow_right_injective (by decide : 2≤2) ((FiniteField.pow_finrank_eq_card 2 K).trans size)

#print axioms binaryAddLinear
#print axioms binaryRingAlgebra
#print axioms add_aut_count
#print axioms field_aut_count
end
end Erdos722.FoldedSystems
