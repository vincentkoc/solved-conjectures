import Green51FrameGrowth
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # Counting ambient affine coordinate changes -/

open Green50Downsets
namespace Green51FrameMass
local notation "F" => ZMod 2

theorem affine_group_order (n : ℕ) :
    Nat.card ((Cube n ≃ₗ[F] Cube n) × Cube n)=
      (∏ i : Fin n, (2^n-2^i.val)) * 2^n := by
  let e : GL (Fin n) F ≃ (Cube n ≃ₗ[F] Cube n) :=
    (Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Cube n))).toEquiv
  rw [Nat.card_prod,←Nat.card_congr e,Matrix.card_GL_field]
  simp [Cube]

theorem order_twelve : Nat.card ((Cube 12 ≃ₗ[F] Cube 12) × Cube 12) =
    26385458351250481733136055834218002085052416000 := by
  rw [affine_group_order]
  decide +kernel

end Green51FrameMass
#print axioms Green51FrameMass.order_twelve
