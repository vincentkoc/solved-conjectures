import Green51BinaryMatrixImageLaw
import Green51InjectionSignalCounts

/-! # the full-rank probability for the zero target -/

open scoped Pointwise

open Finset Module Green51FibreBalance Green51AdaptiveFlatIdentification Green51ConditionalPlaneRanks
open scoped Classical

namespace Green51CubicMatrixProfile

variable {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
  [Fintype U] [Fintype W]

theorem injective_rate (room : finrank F U ≤ finrank F W) :
    (Nat.card {L : U →ₗ[F] W // Function.Injective L}:ℝ)/Nat.card (U →ₗ[F] W) =
      iidFull (finrank F U) (finrank F W) := by
  let d := finrank F U
  let h := finrank F W
  let g := (Module.finBasis F W).equivFun
  let e := (LinearEquiv.congrRight (M := U) g).toEquiv
  have crit (L : U →ₗ[F] W) : Function.Injective L ↔ Function.Injective (e L) := by
    exact ⟨fun hl => g.injective.comp hl,fun hl x y eq => hl (congrArg g eq)⟩
  have num : Nat.card {L : U →ₗ[F] W // Function.Injective L} =
       ∏ i : Fin d,(2^h-2^(i:ℕ)) := by
    have co := Nat.card_congr (e.subtypeEquiv (p := fun L : U →ₗ[F] W => Function.Injective L)
      (q := fun L : U →ₗ[F] (Fin h → F) => Function.Injective L) crit)
    exact co.trans (embedding_count (V := U) h room)
  have wcard : Fintype.card W=2^h := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
  have den : Nat.card (U →ₗ[F] W)=(2^h)^d := by
    rw [←Nat.card_congr ((Module.finBasis F U).constr (M' := W) F).toEquiv,
      Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,wcard]
  rw [num,den,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod,full_ratio room,prod_div_distrib]
  simp only [prod_const,card_univ,Fintype.card_fin]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide : 0 < 2) (i.isLt.le.trans room))]
  push_cast
  rfl

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.injective_rate
