import Green51SeventeenTransitiveOrbit
import Green51SeventeenIncidences

/-! # The labelled orbit and stabilizer of the seventeen-point sets -/

open Finset Green50Downsets Green51TenDimensions Green51GolayWitnesses
open Green51ElevenCone Green51FrameMass
namespace Green51ElevenDeletions
local notation "F" => ZMod 2
local notation "V" => Cube 11

theorem classification (A : Finset V) : (A.card=17 ∧ ¬∃p,FlatAt A p) ↔
    ∃g : Motion V,(shortened.erase 0).image (act g)=A := by
  constructor
  · rintro ⟨size,avoid⟩
    exact one_deletion size avoid
  · rintro ⟨g,rfl⟩
    have ext := (Green51ElevenCone.classification _).mpr ⟨g,rfl⟩
    have hz : (0:V)∈shortened := by decide +kernel
    have inj : Function.Injective (act g) := fun a b eq => g.1.injective (add_right_cancel eq)
    refine ⟨?_,?_⟩
    · rw [card_image_of_injective _ inj,card_erase_of_mem hz,sizes.2]
    · rintro ⟨p,h⟩
      exact ext.2 ⟨p,Green51FlatSections.flat_mono (image_mono (act g) (erase_subset _ _)) h⟩

theorem stabilizer_size : Nat.card {g : Motion V // (shortened.erase 0).image (act g)=shortened.erase 0}=1440 := by
  let e := Equiv.subtypeEquivRight classification
  have sz := labelled_seventeen
  change Nat.card {A : Finset V // A.card=17 ∧ ¬∃p,FlatAt A p}=_ at sz
  rw [Nat.card_congr e] at sz
  have h := orbit_count (shortened.erase 0)
  rw [sz,affine_group_order] at h
  have num : (∏ i : Fin 11,(2^11-2^i.val))*2^11=1092416614568200064760364923585822720*1440 := by decide +kernel
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<1092416614568200064760364923585822720) (h.trans num)

end Green51ElevenDeletions
#print axioms Green51ElevenDeletions.stabilizer_size
