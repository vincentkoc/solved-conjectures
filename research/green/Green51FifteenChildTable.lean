import Green51MarkedInsertionMasks
import Green51FifteenAffineOrbits

/-! # The sixteen-point types reached from each fifteen-point representative -/

open Finset Green50Downsets Green51SixteenPhysical Green51SixteenSites Green51FourSpace
open Green51TenDimensions Green51FifteenModels
namespace Green51CompletionNumbers

private def values : Fin 3 → ℕ := ![28,32,0]
def childTable : Fin 4 → Fin 3 → ℕ := ![![1024,0,0],![16,56,112],![0,81,0],![0,0,72]]

private theorem input (i : Fin 4) : ((masks i).map (decode 11)).Nodup ∧
    (masks i).all (fun v => decide (v<2^11))=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16000 in
private theorem numeric (i : Fin 4) (j : Fin 3) :
    ((available (masks i)).filter (fun u : Fin 2048 => degreeMask (masks i) u.val=values j)).card=childTable i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem representative_children (i : Fin 4) (j : Fin 3) :
    (children (model i) (![28,32,0] j)).card=childTable i j := by
  obtain ⟨nd,lo⟩ := input i
  rw [show model i=sites (masks i) by rfl,count_children _ nd
    (fun v hv => of_decide_eq_true (List.all_eq_true.mp lo v hv)) (valid i).1 (valid i).2]
  exact numeric i j

end Green51CompletionNumbers
#print axioms Green51CompletionNumbers.representative_children
