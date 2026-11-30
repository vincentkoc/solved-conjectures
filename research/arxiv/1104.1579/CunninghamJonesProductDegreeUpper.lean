import CunninghamJonesJointPencilDegree

/-! Cardinality bounds for common splitting fields require no restriction on root collisions. -/
namespace CunninghamChain.JonesJointFields
open Polynomial MulAction
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [CharZero F]

theorem rank_le_factorial (f : F[X]) : Module.finrank F f.SplittingField≤f.natDegree.factorial := by
  let r := toPermHom f.Gal (f.rootSet f.SplittingField)
  have inj : Function.Injective r := by
    intro a b eq
    apply Gal.ext
    intro x hx
    exact congrArg Subtype.val (Equiv.congr_fun eq ⟨x,hx⟩)
  rw [splitting_rank_eq_card]
  apply (Nat.card_le_card_of_injective r inj).trans
  rw [Nat.card_perm]
  exact Nat.factorial_le (f.ncard_rootSet_le f.SplittingField)

theorem product_degree_upper {ι : Type*} (f : ι → F[X]) (A : Finset ι) :
    Module.finrank F (∏ k∈A,f k).SplittingField≤∏ k∈A,(f k).natDegree.factorial := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty,splitting_rank_eq_card,Nat.card_unique]
  | insert i A fresh ih =>
    rw [Finset.prod_insert fresh,Finset.prod_insert fresh,splitting_rank_eq_card]
    apply (Nat.card_le_card_of_injective _ (Gal.restrictProd_injective (f i) (∏ k∈A,f k))).trans
    rw [Nat.card_prod,←splitting_rank_eq_card,←splitting_rank_eq_card]
    exact Nat.mul_le_mul (rank_le_factorial _) ih

#print axioms rank_le_factorial
#print axioms product_degree_upper
end
end CunninghamChain.JonesJointFields
