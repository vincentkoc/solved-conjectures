import Mathlib

/-! Recover the full root permutation group from the splitting degree and ignore unit scalars. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial MulAction
noncomputable section
variable {F : Type*} [Field F]

theorem symmetric_of_splitting_degree {f : F[X]} (sep : f.Separable)
    (order : Module.finrank F f.SplittingField=f.natDegree.factorial) :
    Function.Bijective (toPermHom f.Gal (f.rootSet f.SplittingField)) := by
  classical
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b h
    apply Gal.ext
    intro x hx
    exact congrArg Subtype.val (Equiv.congr_fun h ⟨x,hx⟩)
  · rw [Gal.card_of_separable sep,order,Nat.card_perm,Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree sep (SplittingField.splits f)]

theorem constant_multiple_splitting_degree (f : F[X]) {a : F} (ha : a≠0) :
    Module.finrank F (C a*f).SplittingField=Module.finrank F f.SplittingField := by
  let E := f.SplittingField
  have : IsSplittingField F E (C a*f) := by
    constructor
    · rw [Polynomial.map_mul,Polynomial.map_C]
      exact (Splits.C _).mul (SplittingField.splits f)
    · simpa only [rootSet,aroots_C_mul _ ha] using IsSplittingField.adjoin_rootSet E f
  exact (IsSplittingField.algEquiv E (C a*f)).toLinearEquiv.finrank_eq.symm

#print axioms symmetric_of_splitting_degree
#print axioms constant_multiple_splitting_degree
end
end CunninghamChain.JonesMonodromy
