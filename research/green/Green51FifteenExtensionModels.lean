import Green51SixteenAffineOrbits

/-! # Four fifteen-point representatives and their physical extension counts -/

open Finset Green50Downsets Green51GolayWitnesses Green51SixteenSites Green51SixteenCases
open Green51FourSpace Green51TenDimensions
namespace Green51FifteenModels
local notation "V" => Cube 11

def masks : Fin 4 → List ℕ
  | 0 => units.tail ++ firstExtra
  | 1 => units ++ firstExtra.tail
  | 2 => units.tail ++ secondExtra
  | 3 => units.tail ++ Green51SixteenMaximal.extra

def model (i : Fin 4) := sites (masks i)
def degree : Fin 4 → ℕ := ![1024,184,81,72]

private def parent : Fin 4 → Finset V := ![firstSeed,firstSeed,secondSeed,Green51SixteenMaximal.seed]

set_option maxRecDepth 16000 in
private theorem inputs (i : Fin 4) : ((masks i).map (decode 11)).Nodup ∧
    (masks i).all (fun v => decide (v<2^11))=true ∧ (model i).card=15 ∧ model i⊆parent i := by
  fin_cases i <;> decide +kernel

theorem valid (i : Fin 4) : (model i).card=15 ∧ ¬∃p,FlatAt (model i) p := by
  have h := inputs i
  have bounds : ¬∃p,FlatAt (parent i) p := by
    fin_cases i
    · exact first_type.2.1
    · exact first_type.2.1
    · exact second_type.2.1
    · exact third_type.2.1
  exact ⟨h.2.2.1,fun ⟨p,bad⟩ => bounds ⟨p,Green51FlatSections.flat_mono h.2.2.2 bad⟩⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16000 in
private theorem mask_count (i : Fin 4) : (available (masks i)).card=degree i := by
  fin_cases i <;> decide +kernel

theorem extensions_count (i : Fin 4) : (extensions (model i)).card=degree i := by
  obtain ⟨nd,low,size,_⟩ := inputs i
  have enough : 5≤(model i).card := by omega
  exact (count_extensions (masks i) nd (fun v hv => of_decide_eq_true (List.all_eq_true.mp low v hv))
    enough (valid i).2).trans (mask_count i)

theorem distinct : Function.Injective degree := by decide +kernel

end Green51FifteenModels
#print axioms Green51FifteenModels.valid
#print axioms Green51FifteenModels.extensions_count
#print axioms Green51FifteenModels.distinct
