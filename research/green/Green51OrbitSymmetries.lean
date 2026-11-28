import Green51TwentyLabelCount

/-! # Affine stabilizer orders along an orbit -/

open Finset Green50Downsets Green51TwentyOrbitClassification Green51FrameExtension Green51FrameMass
namespace Green51TwentyLabelCount
local notation "V" => Cube 12

/-- The number of affine changes of coordinates that preserve the set. -/
noncomputable def symmetries (A : Finset V) := Nat.card {g : Change // A.image (applyChange g)=A}

theorem same_symmetries {A B : Finset V} (rel : SameOrbit A B) : symmetries A=symmetries B := by
  let e : {C : Finset V // SameOrbit A C} ≃ {C : Finset V // SameOrbit B C} :=
    Equiv.subtypeEquivRight (fun _ => ⟨orbit_trans (reverse_orbit rel),orbit_trans rel⟩)
  have hA := orbit_mass A
  have hB := orbit_mass B
  rw [←Nat.card_congr e] at hB
  have instanceA : Nonempty {C : Finset V // SameOrbit A C} := ⟨A,orbit_refl A⟩
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hA.trans hB.symm)

end Green51TwentyLabelCount
#print axioms Green51TwentyLabelCount.same_symmetries
