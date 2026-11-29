import Green51ElevenExtensionSums
import Green51SeventeenIncidences

/-! # Labelled avoiders sorted by cardinality and insertion degree -/

open Finset Green50Downsets Green51SixteenSites Green51TenDimensions
open scoped Classical
namespace Green51OrbitPopulations
local notation "V" => Cube 11

noncomputable def level (n : ℕ) : Finset (Finset V) := univ.filter (fun A => A.card=n ∧ ¬∃p,FlatAt A p)
noncomputable def layer (n d : ℕ) := (level n).filter (fun A => (extensions A).card=d)

theorem in_level {A : Finset V} {n : ℕ} : A∈level n ↔ A.card=n ∧ ¬∃p,FlatAt A p := by
  simp only [level,mem_filter,mem_univ,true_and]

theorem in_layer {A : Finset V} {n d : ℕ} :
    A∈layer n d ↔ (A.card=n ∧ ¬∃p,FlatAt A p) ∧ (extensions A).card=d := by
  simp only [layer,mem_filter,in_level]

theorem level_size (n : ℕ) : (level n).card=Nat.card (Green51ElevenDeletions.Level n) := by
  let e : ↥(level n) ≃ Green51ElevenDeletions.Level n := Equiv.subtypeEquivRight fun A => in_level
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr e

end Green51OrbitPopulations
#print axioms Green51OrbitPopulations.level_size
