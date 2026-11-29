import Green51SmallOrbitModels
import Green51FifteenAffineOrbits
import Green51SeventeenAffineCount
import Green51SmallExtensionLowerBound
import Green51SmallMaximalAvoiders

/-! # The possible sizes of maximal affine three-space avoiders -/

open Finset Green50Downsets Green51TenDimensions Green51SixteenSites Green51PerfectColumns
open Green51GolayWitnesses
open scoped Classical
namespace Green51Saturation
local notation "V" => Cube 11

theorem at_least_seventy_two {A : Finset V} (low : 5≤A.card) (cap : A.card≤15)
    (s : ¬∃p,FlatAt A p) : 72≤(extensions A).card := by
  by_cases small : A.card≤13
  · have h := at_least_462 low small s;omega
  by_cases c : A.card=14
  · obtain ⟨i,_,h⟩ := Green51SmallOrbitModels.classification (Or.inr rfl) c s
    rw [h];fin_cases i <;> decide
  exact Green51FifteenOrbits.at_least_seventy_two (by omega) s

theorem maximal_spectrum {A : Finset V} (safe : ¬∃p,FlatAt A p) :
    Maximal A ↔ (A.card=4 ∧ syndrome A=0) ∨
      (A.card=16 ∧ Green51SixteenOrbits.AffineCopy Green51SixteenMaximal.seed A) ∨ A.card=18 := by
  have up : A.card≤18 := by
    by_contra! many
    exact safe ((Green51ElevenThresholds.affine_iff 19).mpr le_rfl A (by omega))
  constructor
  · intro maximal
    by_cases small : A.card≤4
    · exact Or.inl ((maximal_small small).mp maximal)
    by_cases sixteen : A.card=16
    · exact Or.inr (Or.inl ⟨sixteen,(Green51SixteenOrbits.maximal_iff sixteen safe).mp maximal.2⟩)
    have zero := (maximal_iff_degree safe).mp maximal
    by_cases low : A.card≤15
    · have many := at_least_seventy_two (by omega) low safe;omega
    by_cases last : A.card=17
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0<(Green51ElevenDeletions.good A).card by
        rw [Green51ElevenDeletions.twelve last safe];decide)
      have hit : x∈extensions A := mem_filter.mpr ⟨mem_univ _,(Green51ElevenDeletions.good_iff last _).mp hx⟩
      have pos := card_pos.mpr ⟨x,hit⟩;omega
    exact Or.inr (Or.inr (by omega))
  · rintro (⟨four,z⟩|⟨sixteen,copy⟩|top)
    · exact (maximal_small (by omega)).mpr ⟨four,z⟩
    · exact ⟨safe,(Green51SixteenOrbits.maximal_iff sixteen safe).mpr copy⟩
    · refine ⟨safe,fun B sub ok => ?_⟩
      apply (eq_of_subset_of_card_le sub ?_).symm
      by_contra! many
      exact ok ((Green51ElevenThresholds.affine_iff 19).mpr le_rfl B (by omega))

end Green51Saturation
#print axioms Green51Saturation.maximal_spectrum
