import Green51DeletionExtensionTable
import Green51DeletionExtensionMasks

/-! # The deletion table counts physical subsets of each representative -/

open Finset Green50Downsets Green51SixteenSites Green51SixteenCases Green51GolayWitnesses Green51TenDimensions
open Green51FourSpace
open scoped Classical
namespace Green51OrbitPopulations
local notation "V" => Cube 11

def parent : Fin 4 → Finset V := ![firstSeed,secondSeed,Green51SixteenMaximal.seed,shortened.erase 0]

private theorem safe_parent (i : Fin 4) : ¬∃p,FlatAt (parent i) p := by
  fin_cases i
  · exact first_type.2.1
  · exact second_type.2.1
  · exact third_type.2.1
  · exact fun ⟨p,h⟩ => no_affine ⟨p,Green51FlatSections.flat_mono (erase_subset _ _) h⟩

set_option maxRecDepth 16000 in
private theorem inputs (i : Fin 4) : sites (labels i)=parent i ∧ ((labels i).map (decode 11)).Nodup ∧
    (labels i).all (fun v => decide (v<2^11))=true ∧ 6≤(parent i).card := by
  fin_cases i <;> decide +kernel

private theorem count_map_hits (s : List ℕ) (f : ℕ → ℕ) (d : ℕ) :
    s.countP (fun x => decide (f x=d))=(s.map f).count d := by
  induction s with
  | nil => simp only [List.countP_nil,List.map_nil,List.count_nil]
  | cons x t ih => by_cases h : f x=d <;> simp [List.countP_cons,List.count_cons,h,ih]

theorem deletion_counts (i : Fin 4) (d : ℕ) :
    (older (parent i) d).card=(deletionDegrees i).count d := by
  obtain ⟨p,nd,low,large⟩ := inputs i
  rw [←p,older_counts _ nd (fun v hv => of_decide_eq_true (List.all_eq_true.mp low v hv))
    (p.symm ▸ large) (p.symm ▸ safe_parent i)]
  rw [(List.Nodup.of_map _ nd).card_eq_countP,←exact_deletions i]
  let f (x : ℕ) := (available (without (labels i) x)).card
  change (labels i).countP (fun x => decide (f x=d))=((labels i).map f).count d
  exact count_map_hits _ _ _

end Green51OrbitPopulations
#print axioms Green51OrbitPopulations.deletion_counts
