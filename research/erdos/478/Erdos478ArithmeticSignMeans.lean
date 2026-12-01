import Erdos478ParityProductFormula

/-! Product permutation averages indexed by an explicit predicate on signs. -/
namespace Erdos478.JacobiClasses
open Equiv FrobeniusCounts ParityResolved
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] (k : I → ℕ)

def criterionMean (P : (I → ℤˣ) → Prop) (w : ((i : I) → Perm (Fin (k i))) → ℝ) : ℝ :=
  uniform {s : I → ℤˣ // P s} (fun s ↦ uniform (signRows (fun i ↦ Fin (k i)) s.val)
    (fun π ↦ w (fun i ↦ (π i).val)))

theorem criterion_of_coset (W : Subgroup (I → ℤˣ)) (z : I → ℤˣ) (P : (I → ℤˣ) → Prop)
    (h : ∀ s,s*z⁻¹∈W ↔ P s) (w : ((i : I) → Perm (Fin (k i))) → ℝ) :
    parityMean W z w=criterionMean k P w := by
  have eq : P=(fun s ↦ s*z⁻¹∈W) := funext fun s ↦ propext (h s).symm
  subst P
  unfold parityMean criterionMean
  congr!

#print axioms criterionMean
#print axioms criterion_of_coset
end
end Erdos478.JacobiClasses
