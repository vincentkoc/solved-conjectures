import Erdos722PencilRankSpheres

/-! Interchanging the two counts fixes a direction component and varies
the nonzero displacement. The first sphere then has the product-subgroup order. -/
namespace Erdos722.PencilDistances
open CompositumPencils
variable {K : Type*} [Field K] (E F : Subfield K)

def directionFiber (u : localDirections E F) :
    {d : localDirections E F // classOf E F u=classOf E F d} ≃
      (scalarUnits E⊔scalarUnits F).subgroupOf (localDirections E F) where
  toFun d := ⟨u⁻¹*d.val,QuotientGroup.eq.mp d.property⟩
  invFun h := ⟨u*h.val,QuotientGroup.eq.mpr (by simp)⟩
  left_inv d := Subtype.ext (by simp)
  right_inv h := Subtype.ext (by simp)

theorem direction_fiber_count (u : localDirections E F) :
    Nat.card {d : localDirections E F // classOf E F u=classOf E F d}=
      Nat.card (scalarUnits E⊔scalarUnits F : Subgroup Kˣ) := by
  let H := scalarUnits E⊔scalarUnits F
  have le : H≤localDirections E F := sup_le
    (fun _ h ↦ (show E≤E⊔F from le_sup_left) h) (fun _ h ↦ (show F≤E⊔F from le_sup_right) h)
  exact Nat.card_congr ((directionFiber E F u).trans (Subgroup.subgroupOfEquivOfLe le).toEquiv)

variable [DecidableEq K] [Fintype K] [Fintype E] [Fintype F]

theorem displacement_spheres (size : Nat.card (↥(E⊔F))=(Nat.card F)^2) (x : K) (u : localDirections E F) :
    Nat.card {d // exactCost E F x u d 1}=Nat.card (scalarUnits E⊔scalarUnits F : Subgroup Kˣ) ∧
    Nat.card {d // exactCost E F x u d 2}=Nat.card (↥(E⊔F))-1-Nat.card (scalarUnits E⊔scalarUnits F : Subgroup Kˣ) := by
  classical
  simp_rw [cost_one E F,cost_two E F size]
  refine ⟨direction_fiber_count E F u,?_⟩
  rw [←direction_fiber_count E F u,←unit_count (E⊔F)]
  let := Fintype.ofFinite (localDirections E F)
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.directionFiber
#print axioms Erdos722.PencilDistances.direction_fiber_count
#print axioms Erdos722.PencilDistances.displacement_spheres
