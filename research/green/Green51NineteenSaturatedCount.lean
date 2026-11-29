import Green51NineteenSpectrum
import Green51OrbitSymmetries
import Green51NineteenColumns
import Green51NineteenOrder14

/-! # Labelled cardinality of the maximal nineteen-point orbit -/

open Finset Green50Downsets Green51TenDimensions Green51TwentyOrbitClassification
open Green51TwentyLabelCount Green51CompletionModels Green51CompletionRows Green51NineteenSpectrum
open Green51FrameMass Green51FrameExtension
namespace Green51NineteenMass
local notation "V" => Cube 12

theorem model_order (j : Fin 23) : symmetries (model j)=
    Nat.card (Green51ColumnGroup.group (Green51NineteenColumns.multiplicity j)) *
      Green51NineteenColumns.fibreFactor j := by
  have h := Green51SiteStabilizer.group_card (Green51NineteenRelations.site j)
    (Green51NineteenRelations.site_injective j) (Green51NineteenRelations.contains j)
  rw [Green51NineteenRelations.site_image] at h
  exact h.symm.trans (Green51NineteenColumns.count j)

theorem maximal_order : symmetries (model 14)=48 := by
  rw [model_order,Green51NineteenColumnOrders.model14]
  decide +kernel

theorem saturated_count :
    Nat.card {A : Finset V // (A.card=19 ∧ ¬∃ p,FlatAt A p) ∧ (completions A).card=0} =
      549697048984385036107001163212875043438592000 := by
  let j : ↥accepted := ⟨14,by decide +kernel⟩
  have e : {A : Finset V // (A.card=19 ∧ ¬∃ p,FlatAt A p) ∧ (completions A).card=0} ≃
      {A : Finset V // SameOrbit (model 14) A} := Equiv.subtypeEquivRight (fun A => by
    constructor
    · rintro ⟨⟨size,avoid⟩,none⟩
      exact reverse_orbit (orbit_trans ((saturated_iff size avoid).1.mp none) seed_model)
    · intro rel
      have avoid := preserves_avoidance rel (accepted_avoids j)
      have size : A.card=19 := by
        obtain ⟨g,t,rfl⟩ := rel
        rw [card_image_of_injective _ (fun _ _ eq => g.injective (add_right_cancel eq))]
        exact (table 14).2.2
      refine ⟨⟨size,avoid⟩,?_⟩
      rw [←completions_card_congr rel,number]
      decide +kernel)
  rw [Nat.card_congr e]
  have h := (orbit_mass (model 14)).trans order_twelve
  change _ * symmetries (model 14)=_ at h
  rw [maximal_order] at h
  omega

end Green51NineteenMass
#print axioms Green51NineteenMass.model_order
#print axioms Green51NineteenMass.maximal_order
#print axioms Green51NineteenMass.saturated_count
