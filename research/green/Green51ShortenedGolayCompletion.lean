import Green51SmallOrbitModels
import Green51SmallCompletionLifts

/-! # Recognizing all restrictions of the eighteen shortened Golay columns -/

open Finset Green50Downsets Green51TenDimensions Green51SixteenSites Green51SixteenCases
open Green51PerfectColumns Green51SixteenPhysical Green51SixteenOrbits Green51SixteenCertificates
open scoped Classical
namespace Green51SmallCompletion
local notation "V" => Cube 11

private theorem first_fits : Fits firstSeed :=
  from_sixteen first_type.1 (by rw [first_count]; decide)

private theorem second_fits : Fits secondSeed :=
  from_sixteen second_type.1 (by rw [second_count]; decide)

private theorem small_fits {n : ℕ} (len : n=13 ∨ n=14) {A : Finset V}
    (size : A.card=n) (good : Clean A) : Fits A := by
  obtain ⟨i,copy,_⟩ := Green51SmallOrbitModels.classification len size (safe_of_clean good (by omega))
  by_cases lower : i.val < 3
  · apply fits_copy copy (fits_mono (Green51SmallOrbitModels.inside len i) ?_)
    fin_cases i
    · exact first_fits
    · exact first_fits
    · exact second_fits
    · exact False.elim ((by decide : ¬(3:Fin 5).val < 3) lower)
    · exact False.elim ((by decide : ¬(4:Fin 5).val < 3) lower)
  · obtain ⟨inc,nt,z⟩ := Green51SmallOrbitModels.marked len i (by omega)
    exact (clean_excludes_mark copy good inc nt z).elim

private theorem fifteen_fits {A : Finset V} (c : A.card=15) (good : Clean A) : Fits A := by
  obtain ⟨i,copy,_⟩ := Green51FifteenOrbits.classification c (safe_of_clean good (by omega))
  fin_cases i
  · exact fits_copy copy (fits_mono (by decide +kernel : Green51FifteenModels.model 0 ⊆ firstSeed) first_fits)
  · exact fits_copy copy (fits_mono (by decide +kernel : Green51FifteenModels.model 1 ⊆ firstSeed) first_fits)
  · exact fits_copy copy (fits_mono (by decide +kernel : Green51FifteenModels.model 2 ⊆ secondSeed) second_fits)
  · obtain ⟨inc,nt,z⟩ : Green51SmallOrbitModels.tenWitness ⊆ Green51FifteenModels.model 3 ∧
        Green51SmallOrbitModels.tenWitness.card=10 ∧ syndrome Green51SmallOrbitModels.tenWitness=0 := by decide +kernel
    exact (clean_excludes_mark copy good inc nt z).elim

private theorem sixteen_fits {A : Finset V} (c : A.card=16) (good : Clean A) : Fits A := by
  rcases Green51SixteenOrbits.classification c (safe_of_clean good (by omega)) with ⟨copy,_⟩|⟨copy,_⟩|⟨copy,_⟩
  · exact fits_copy copy first_fits
  · exact fits_copy copy second_fits
  · obtain ⟨_,_,sub,nt,z⟩ := Green51SixteenMaximal.certificates
    exact (clean_excludes_mark copy good sub nt z).elim

/-- The forbidden even relation sizes characterize containment in the eighteen-column orbit. -/
theorem extension_iff (A : Finset V) : Fits A ↔ Clean A := by
  refine ⟨fits_clean,fun good => ?_⟩
  by_cases small : A.card ≤ 13
  · obtain ⟨B,sub,c,h⟩ := reach_thirteen small good
    exact fits_mono sub (small_fits (Or.inl rfl) c h)
  have safe := safe_of_clean good (by omega)
  have max : A.card ≤ 18 := by
    by_contra! large
    exact safe ((Green51ElevenThresholds.affine_iff 19).mpr le_rfl A large)
  have cases : A.card=14 ∨ A.card=15 ∨ A.card=16 ∨ A.card=17 ∨ A.card=18 := by omega
  rcases cases with c|c|c|c|c
  · exact small_fits (Or.inr rfl) c good
  · exact fifteen_fits c good
  · exact sixteen_fits c good
  · exact from_seventeen c safe
  · exact from_eighteen c safe

/-- Among avoiders of size at least five, a ten-point relation is the only further obstruction. -/
theorem avoider_iff {A : Finset V} (size : 5 ≤ A.card) :
    Fits A ↔ (¬∃p,FlatAt A p) ∧ (subsets A 10).card=0 := by
  rw [extension_iff]
  refine ⟨fun h => ⟨safe_of_clean h size,clean_tens h⟩,?_⟩
  rintro ⟨safe,tens⟩ T inc c z
  simp only [mem_insert,mem_singleton] at c
  rcases c with four|six|ten|sixteen
  · exact safe ((Green51AffineRankTest.affine_iff A size).mpr (Or.inl ⟨T,inc,Or.inl four,z⟩))
  · exact safe ((Green51AffineRankTest.affine_iff A size).mpr (Or.inl ⟨T,inc,Or.inr six,z⟩))
  · have hit : 0 < (subsets A 10).card := card_pos.mpr
      ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inc,ten⟩,z⟩⟩
    omega
  · exact safe ((Green51AffineRankTest.affine_iff A size).mpr (Or.inr ⟨T,inc,sixteen,z,
      by simpa [Cube] using Submodule.finrank_le (Green51PairedTypes.directions T)⟩))

end Green51SmallCompletion
#print axioms Green51SmallCompletion.extension_iff
#print axioms Green51SmallCompletion.avoider_iff
