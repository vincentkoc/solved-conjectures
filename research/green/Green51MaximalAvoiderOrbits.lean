import Green51ElevenExtremalMass
import Green51SixteenAffineOrbits
import Green51MaximalAvoiderSizes
import Green51ZeroSumPlaneOrbit

/-! # Three affine orbits of maximal avoiders in the eleven-cube -/

open Finset Green50Downsets Green51TenDimensions Green51PerfectColumns Green51SixteenOrbits
open Green51GolayWitnesses Green51SixteenCases
open scoped Classical
namespace Green51Saturation
local notation "V" => Cube 11

theorem maximal_orbit {A B : Finset V} (ha : Maximal A) (hb : Maximal B) :
    AffineCopy A B ↔ A.card=B.card := by
  constructor
  · rintro ⟨g,t,rfl⟩
    exact (card_image_of_injective _ (fun x y h => g.injective (add_right_cancel h))).symm
  · intro eq
    rcases (maximal_spectrum ha.1).mp ha with ⟨c,z⟩|⟨c,_⟩|c
    · have d := eq.symm.trans c
      exact planes_one_orbit c d z ((maximal_small (by omega)).mp hb).2
    · exact (invariant_iff c (eq.symm.trans c) ha.1 hb.1).mpr
        (((maximal_iff_degree ha.1).mp ha).trans ((maximal_iff_degree hb.1).mp hb).symm)
    · exact Green51ElevenCone.one_orbit c (eq.symm.trans c) ha.1 hb.1

theorem sizes_iff (n : ℕ) : (∃ A : Finset V,Maximal A ∧ A.card=n) ↔ n=4 ∨ n=16 ∨ n=18 := by
  constructor
  · rintro ⟨A,h,rfl⟩
    rcases (maximal_spectrum h.1).mp h with ⟨c,_⟩|⟨c,_⟩|c <;> simp [*]
  · rintro (rfl|rfl|rfl)
    · obtain ⟨A,h⟩ := card_pos.mp (show 0<planes.card by rw [planes_card];decide)
      obtain ⟨c,z⟩ := (mem_filter.mp h).2
      exact ⟨A,(maximal_small (by omega)).mpr ⟨c,z⟩,c⟩
    · exact ⟨Green51SixteenMaximal.seed,(maximal_iff_degree third_type.2.1).mpr
        Green51SixteenCertificates.third_count,third_type.1⟩
    · exact ⟨shortened,(maximal_spectrum no_affine).mpr (Or.inr (Or.inr sizes.2)),sizes.2⟩

end Green51Saturation
#print axioms Green51Saturation.maximal_orbit
#print axioms Green51Saturation.sizes_iff
