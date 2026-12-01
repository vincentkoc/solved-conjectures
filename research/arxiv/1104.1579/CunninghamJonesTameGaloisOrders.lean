import CunninghamJonesTameSplittingDegrees
import Mathlib.FieldTheory.Galois.Basic

/-! Comparison with the canonical splitting-field construction and
the order of the local Jones Galois group. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField Module
noncomputable section

theorem canonical_degree (P : LocalPolynomial) :
    finrank ℚ_[2] P.SplittingField=finrank ℚ_[2] (localSplitting P) := by
  let : P.IsSplittingField ℚ_[2] (localSplitting P) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  exact (IsSplittingField.algEquiv (localSplitting P) P).symm.toLinearEquiv.finrank_eq

theorem local_galois_order {h t : ℕ} (ot : Odd t) (hp : 0<h) :
    Nat.card ((localJones t (2^h)).SplittingField ≃ₐ[ℚ_[2]] (localJones t (2^h)).SplittingField)=h*(2^h-1) := by
  let : IsGalois ℚ_[2] (localJones t (2^h)).SplittingField := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  rw [IsGalois.card_aut_eq_finrank,canonical_degree,odd_jones_splitting_degree ot hp]

#print axioms canonical_degree
#print axioms local_galois_order
end
end CunninghamChain.JonesFactorCounting.TameFields
