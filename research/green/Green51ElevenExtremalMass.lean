import Green51ElevenConeOrbit
import Green51ElevenConeStabilizer
import Green51AffineMotionMass
import Green51NineteenMass
import Green51ElevenThresholds

/-! # The labelled extremizers in eleven binary dimensions -/

open Finset Green50Downsets Green51TenDimensions Green51NineteenSpectrum
open Green51TwentyLabelCount Green51CompletionModels Green51GolayWitnesses Green51NineteenMass Green51FrameMass
open scoped Pointwise
namespace Green51ElevenCone
local notation "F" => ZMod 2

theorem model_symmetries : Nat.card (stabilizes shortened)=2160 := by
  have h := stabilizer_count (B:=shortened) sizes.2 no_affine
    (by decide +kernel) (by decide +kernel)
  obtain ⟨g,t,eq,_⟩ := normalized sizes.2 no_affine
  calc
    _ = Nat.card (stabilizes (cone shortened)) := h
    _ = symmetries (model 5) := same_symmetries ⟨g,t,eq⟩
    _ = 2160 := verified 5 (by decide +kernel)

theorem classification (A : Finset Base) : (A.card=18 ∧ ¬∃p,FlatAt A p) ↔
    ∃ g : Motion Base,shortened.image (act g)=A := by
  constructor
  · rintro ⟨size,avoid⟩
    obtain ⟨g,t,eq⟩ := one_orbit sizes.2 size no_affine avoid
    exact ⟨(g,t),eq⟩
  · rintro ⟨⟨g,t⟩,rfl⟩
    refine ⟨(card_image_of_injective _ (fun _ _ h => g.injective (add_right_cancel h))).trans sizes.2,?_⟩
    rintro ⟨p,h⟩
    obtain ⟨x,rfl⟩ := g.surjective p
    apply no_affine
    refine ⟨x,(flat_image g.toLinearMap g.injective shortened x).mp ?_⟩
    have eq : shortened.image (act (g,t)) = (shortened.image g).image (fun x => t+x) := by
      rw [image_image]
      exact image_congr (fun x _ => add_comm _ _)
    rw [eq] at h
    unfold FlatAt at h ⊢
    rwa [Green51PairedTypes.translated_double] at h

theorem labelled_total : Nat.card {A : Finset Base // A.card=18 ∧ ¬∃p,FlatAt A p} =
    728277743045466709840243282390548480 := by
  let e := Equiv.subtypeEquivRight classification
  rw [Nat.card_congr e]
  have h := orbit_count shortened
  change _ * Nat.card (stabilizes shortened)=_ at h
  rw [model_symmetries,affine_group_order] at h
  have num : (∏ i : Fin 11,(2^11-2^i.val))*2^11 = 728277743045466709840243282390548480*2160 :=
    by decide +kernel
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0<2160) (h.trans num)

end Green51ElevenCone
#print axioms Green51ElevenCone.classification
#print axioms Green51ElevenCone.labelled_total
