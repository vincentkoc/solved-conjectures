import Erdos478ProjectiveCollisionCapacity
import Erdos478PencilCarrierBudgets

/-! A projective carrier allowed at one level remains admissible when both budgets grow. -/
namespace Erdos478.ProjectiveErasures
open QuadraticPencils
noncomputable section

theorem mixed_carrier_mono {p i j : ℕ} (pp : 0<p) (le : i≤j) (W : Finset ℕ) :
    MixedCarrier p i i W → MixedCarrier p j j W := by
  rintro (h|⟨a,b,c,d,C,det,dbl,size,inc⟩)
  · exact Or.inl (pencil_carrier_mono pp le _ h)
  · exact Or.inr ⟨a,b,c,d,C,det,dbl.trans (Nat.mul_le_mul_right _ le),carrier_size_mono pp le size,inc⟩

#print axioms mixed_carrier_mono
end
end Erdos478.ProjectiveErasures
