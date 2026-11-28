import Green51EffectiveTwenty
import Green51FrameOrbitMass
import Green51OrbitPartition

/-! # Counting labelled extremizers in terms of their affine stabilizers -/
open Finset Green50Downsets Green51TwentyCodeModels Green51TwentyOrbitClassification
open Green51FrameMass Green51FrameExtension Green51TenDimensions
open scoped Classical Pointwise
namespace Green51TwentyLabelCount
local notation "V" => Cube 12

def Extremal (A : Finset V) : Prop := A.card=20 ∧ ¬∃ p,FlatAt A p

theorem reverse_orbit {A B : Finset V} (h : SameOrbit A B) : SameOrbit B A := by
  obtain ⟨g,t,rfl⟩ := h
  refine ⟨g.symm,-g.symm t,?_⟩
  simp [image_image,Function.comp_def,add_assoc]

theorem partition : Nat.card {A : Finset V // Extremal A} =
    ∑ j : ↥surviving, Nat.card {A : Finset V // SameOrbit (labelSet j.val) A} := by
  apply Green51OrbitPartition.mass
  · intro j A h
    have s := preserves_avoidance h ((avoids j.val).mpr j.property)
    refine ⟨?_,s⟩
    obtain ⟨g,t,rfl⟩ := h
    rw [card_image_of_injective _ (fun _ _ eq => g.injective (add_right_cancel eq))]
    simp [labelSet,card_image_of_injective _ (injective_site _)]
  · rintro A ⟨size,h⟩
    obtain ⟨j,rel,unique⟩ := (Green51EffectiveTwenty.classification A size).mp h
    exact ⟨j,reverse_orbit rel,fun k hk => unique k (reverse_orbit hk)⟩

noncomputable def symmetryCount (j : Fin 21) :=
  Nat.card {a : Change // (labelSet j).image (applyChange a)=labelSet j}

theorem single (j : Fin 21) :
    Nat.card {A : Finset V // SameOrbit (labelSet j) A} * symmetryCount j =
    26385458351250481733136055834218002085052416000 :=
  (orbit_mass (labelSet j)).trans order_twelve

def orders : Fin 21 → ℕ := ![0,0,0,0,0,0,96,8,48,8,120,48,16,0,4320,0,0,0,0,240,0]

/-- Evaluate the labelled count from the nine stabilizer orders. -/
theorem total_of_orders (given : ∀ j∈surviving,symmetryCount j=orders j) :
    Nat.card {A : Finset V // Extremal A} =
      9955624331606084542826798844855403564498944000 := by
  rw [partition]
  calc
    _ = ∑ j : ↥surviving,26385458351250481733136055834218002085052416000 / orders j.val := by
      apply sum_congr rfl
      intro j _
      have nz := (show ∀ k∈surviving,orders k≠0 by decide +kernel) j.val j.property
      have h := single j.val
      rw [given _ j.property] at h
      exact Nat.eq_div_of_mul_eq_right nz (by first | exact h | simpa only [Nat.mul_comm] using h)
    _ = _ := by decide +kernel
end Green51TwentyLabelCount
#print axioms Green51TwentyLabelCount.reverse_orbit
#print axioms Green51TwentyLabelCount.partition
#print axioms Green51TwentyLabelCount.single
#print axioms Green51TwentyLabelCount.total_of_orders
