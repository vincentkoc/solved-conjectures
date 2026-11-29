import Green51NineteenFlags
import Green51NineteenSaturatedCount
import Green51NineteenOrder05
import Green51NineteenOrder07
import Green51NineteenOrder08
import Green51NineteenOrder09
import Green51NineteenOrder10
import Green51NineteenOrder11
import Green51NineteenOrder15
import Green51NineteenOrder16
import Green51NineteenOrder17
import Green51NineteenOrder18
import Green51NineteenOrder19
import Green51NineteenOrder20
import Green51NineteenOrder21
import Green51NineteenOrder22

/-! # Labelled nineteen-point sets with an affine-three-space-free double -/

open Finset Green50Downsets Green51TenDimensions Green51TwentyOrbitClassification
open Green51FrameMass Green51FrameExtension Green51TwentyLabelCount
open Green51CompletionModels Green51CompletionRows Green51NineteenSpectrum
namespace Green51NineteenMass
local notation "V" => Cube 12

def orders : Fin 23 → ℕ := ![0,0,0,0,0,2160,0,480,16,32,240,1440,0,0,48,8,16,4,4,4,96,8,6]

theorem verified (j : Fin 23) (hj : j∈accepted) : symmetries (model j)=orders j := by
  fin_cases j
  · exact False.elim ((show (0 : Fin 23) ∉ accepted by decide +kernel) hj)
  · exact False.elim ((show (1 : Fin 23) ∉ accepted by decide +kernel) hj)
  · exact False.elim ((show (2 : Fin 23) ∉ accepted by decide +kernel) hj)
  · exact False.elim ((show (3 : Fin 23) ∉ accepted by decide +kernel) hj)
  · exact False.elim ((show (4 : Fin 23) ∉ accepted by decide +kernel) hj)
  · change symmetries (model 5) = orders 5
    rw [model_order, Green51NineteenColumnOrders.model05]
    decide +kernel
  · exact False.elim ((show (6 : Fin 23) ∉ accepted by decide +kernel) hj)
  · change symmetries (model 7) = orders 7
    rw [model_order, Green51NineteenColumnOrders.model07]
    decide +kernel
  · change symmetries (model 8) = orders 8
    rw [model_order, Green51NineteenColumnOrders.model08]
    decide +kernel
  · change symmetries (model 9) = orders 9
    rw [model_order, Green51NineteenColumnOrders.model09]
    decide +kernel
  · change symmetries (model 10) = orders 10
    rw [model_order, Green51NineteenColumnOrders.model10]
    decide +kernel
  · change symmetries (model 11) = orders 11
    rw [model_order, Green51NineteenColumnOrders.model11]
    decide +kernel
  · exact False.elim ((show (12 : Fin 23) ∉ accepted by decide +kernel) hj)
  · exact False.elim ((show (13 : Fin 23) ∉ accepted by decide +kernel) hj)
  · change symmetries (model 14) = orders 14
    rw [model_order, Green51NineteenColumnOrders.model14]
    decide +kernel
  · change symmetries (model 15) = orders 15
    rw [model_order, Green51NineteenColumnOrders.model15]
    decide +kernel
  · change symmetries (model 16) = orders 16
    rw [model_order, Green51NineteenColumnOrders.model16]
    decide +kernel
  · change symmetries (model 17) = orders 17
    rw [model_order, Green51NineteenColumnOrders.model17]
    decide +kernel
  · change symmetries (model 18) = orders 18
    rw [model_order, Green51NineteenColumnOrders.model18]
    decide +kernel
  · change symmetries (model 19) = orders 19
    rw [model_order, Green51NineteenColumnOrders.model19]
    decide +kernel
  · change symmetries (model 20) = orders 20
    rw [model_order, Green51NineteenColumnOrders.model20]
    decide +kernel
  · change symmetries (model 21) = orders 21
    rw [model_order, Green51NineteenColumnOrders.model21]
    decide +kernel
  · change symmetries (model 22) = orders 22
    rw [model_order, Green51NineteenColumnOrders.model22]
    decide +kernel

theorem labelled (j : ↥accepted) : Nat.card {A : Finset V // SameOrbit (model j.val) A} =
    26385458351250481733136055834218002085052416000 / orders j.val := by
  have h := (orbit_mass (model j.val)).trans order_twelve
  change _ * symmetries (model j.val)=_ at h
  rw [verified _ j.property] at h
  have nz := (show ∀ i∈accepted,orders i≠0 by decide +kernel) _ j.property
  exact Nat.eq_div_of_mul_eq_right nz (by simpa only [Nat.mul_comm] using h)

private theorem member (j : ↥accepted) {A : Finset V} (rel : SameOrbit (model j.val) A) :
    Avoiding A := by
  refine ⟨?_,preserves_avoidance rel (accepted_avoids j)⟩
  obtain ⟨g,t,rfl⟩ := rel
  rw [card_image_of_injective _ (fun _ _ eq => g.injective (add_right_cancel eq))]
  exact (table _).2.2

theorem total : Nat.card {A : Finset V // Avoiding A} =
    35925756023623919804237564911312566727842201600 := by
  calc
    _ = ∑ j : ↥accepted,Nat.card {A : Finset V // SameOrbit (model j.val) A} := by
      apply Green51OrbitPartition.mass
      · exact fun j _ => member j
      · rintro A ⟨size,avoid⟩
        obtain ⟨j,h,unique⟩ := (Green51NineteenSpectrum.classification A size).mp avoid
        exact ⟨j,reverse_orbit h,fun k hk => unique k (reverse_orbit hk)⟩
    _ = ∑ j : ↥accepted,26385458351250481733136055834218002085052416000 / orders j.val := by simp_rw [labelled]
    _ = _ := by decide +kernel

theorem affine_group_ratio :
    2160 * Nat.card {A : Finset V // Avoiding A}=2941 * Nat.card Change := by
  rw [total,order_twelve]

/-- Choose uniformly among labelled avoiding nineteen-point sets. The exact
proportion with no possible twentieth point is 45/2941. -/
theorem saturated_share :
    2941 * Nat.card {A : Finset V // Avoiding A ∧ (completions A).card=0} =
      45 * Nat.card {A : Finset V // Avoiding A} := by
  rw [total]
  change 2941 * Nat.card {A : Finset V // (A.card=19 ∧ ¬∃ p,FlatAt A p) ∧ (completions A).card=0}=_
  rw [saturated_count]

/-- The mean number of physical one-point completions is 16300/2941. -/
theorem mean_completions :
    2941 * Nat.card Flag=16300 * Nat.card {A : Finset V // Avoiding A} := by
  rw [flags,Green51TwentyLabelCount.total,total]

end Green51NineteenMass
#print axioms Green51NineteenMass.verified
#print axioms Green51NineteenMass.labelled
#print axioms Green51NineteenMass.total
#print axioms Green51NineteenMass.affine_group_ratio
#print axioms Green51NineteenMass.saturated_share
#print axioms Green51NineteenMass.mean_completions
