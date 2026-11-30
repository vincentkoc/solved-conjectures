import Green51BinaryQuotientCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # The classical general linear group factor for binary output coordinates -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles
open scoped Classical

theorem output_card (r : ℕ) : Nat.card (OutputAut r)=∏ i : Fin r,(2^r-2^(i:ℕ)) := by
  let e : Matrix.GeneralLinearGroup (Fin r) (ZMod 2) ≃ OutputAut r :=
    Matrix.GeneralLinearGroup.toLin.toEquiv.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Cube r)).toEquiv
  rw [←Nat.card_congr e,Matrix.card_GL_field,ZMod.card]

theorem output_card_pos (r : ℕ) : 0< Nat.card (OutputAut r) := by
  rw [output_card]
  exact prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) i.isLt)

theorem output_card_one : Nat.card (OutputAut 1)=1 := by rw [output_card,Fin.prod_univ_one];decide

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.output_card
#print axioms Green51AffineCountConcentration.output_card_pos
#print axioms Green51AffineCountConcentration.output_card_one
