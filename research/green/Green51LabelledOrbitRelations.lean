import Green51LabelledOrbitIncidences
import Green51DeletionExtensionCounts
import Green51SeventeenTransitiveOrbit

/-! # Incidence relations for the four and three affine orbits -/

open Finset Green50Downsets Green51SixteenSites Green51TenDimensions Green51CompletionNumbers
open Green51FifteenModels Green51SixteenCases Green51GolayWitnesses
open scoped Classical
namespace Green51OrbitPopulations
local notation "V" => Cube 11

def midDegree : Fin 3 → ℕ := ![28,32,0]
def parentIndex (i : Fin 3) : Fin 4 := i.castAdd 1

private theorem parent_copy (i : Fin 3) {B : Finset V} (h : B∈layer 16 (midDegree i)) :
    Green51SixteenOrbits.AffineCopy (parent (parentIndex i)) B := by
  obtain ⟨⟨sz,ok⟩,d⟩ := in_layer.mp h
  have cls := Green51SixteenOrbits.classification sz ok
  fin_cases i
  · change (extensions B).card=28 at d
    rcases cls with h|⟨_,eq⟩|⟨_,eq⟩
    · exact h.1
    · omega
    · omega
  · change (extensions B).card=32 at d
    rcases cls with ⟨_,eq⟩|h|⟨_,eq⟩
    · omega
    · exact h.1
    · omega
  · change (extensions B).card=0 at d
    rcases cls with ⟨_,eq⟩|⟨_,eq⟩|h
    · omega
    · omega
    · exact h.1

theorem incidence_fifteen (i : Fin 4) (j : Fin 3) :
    (layer 15 (degree i)).card*childTable i j=
      (layer 16 (midDegree j)).card*((deletionDegrees (parentIndex j)).count (degree i)) := by
  apply balance
  · intro A ha
    obtain ⟨⟨sz,safe⟩,h⟩ := in_layer.mp ha
    obtain ⟨k,deg,_,table⟩ := fifteen sz safe
    have eq := distinct (deg.symm.trans h)
    subst k
    exact table j
  · intro B hb
    obtain ⟨g,t,rfl⟩ := parent_copy j hb
    exact (older_image _ g t _).symm.trans (deletion_counts _ _)

theorem incidence_sixteen (j : Fin 3) :
    (layer 16 (midDegree j)).card*(midDegree j)=
      (layer 17 12).card*((deletionDegrees 3).count (midDegree j)) := by
  apply balance
  · intro A ha
    obtain ⟨⟨size,_⟩,deg⟩ := in_layer.mp ha
    rw [all_to_seventeen size,deg]
  · intro B hb
    obtain ⟨⟨size,safe⟩,_⟩ := in_layer.mp hb
    obtain ⟨⟨g,t⟩,img⟩ := Green51ElevenDeletions.one_deletion size safe
    change (parent 3).image (fun x => g x+t)=B at img
    rw [←img,←older_image];exact deletion_counts _ _

end Green51OrbitPopulations
#print axioms Green51OrbitPopulations.incidence_sixteen
