import Green51CompletionTable
import Green51Frame20CasesD

/-! # Exact nineteen-point completions for frame rows 18–22 -/

open Green51FrameMaps Green51CompletionRows
namespace Green51CompletionModels

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000

set_option exponentiation.threshold 5000 in
theorem completions18 : completions (model 18) = sites (additions 18) := by
  apply from_row 18 Green51Frame20.evidence18
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions19 : completions (model 19) = sites (additions 19) := by
  apply from_row 19 Green51Frame20.evidence19
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions20 : completions (model 20) = sites (additions 20) := by
  apply from_row 20 Green51Frame20.evidence20
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions21 : completions (model 21) = sites (additions 21) := by
  apply from_row 21 Green51Frame20.evidence21
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions22 : completions (model 22) = sites (additions 22) := by
  apply from_row 22 Green51Frame20.evidence22
  all_goals decide +kernel

end Green51CompletionModels
#print axioms Green51CompletionModels.completions18
#print axioms Green51CompletionModels.completions19
#print axioms Green51CompletionModels.completions20
#print axioms Green51CompletionModels.completions21
#print axioms Green51CompletionModels.completions22
