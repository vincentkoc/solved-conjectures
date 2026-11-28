import Green51CompletionTable
import Green51Frame20CasesB

/-! # Exact nineteen-point completions for frame rows 6–11 -/

open Green51FrameMaps Green51CompletionRows
namespace Green51CompletionModels

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000

set_option exponentiation.threshold 5000 in
theorem completions6 : completions (model 6) = sites (additions 6) := by
  apply from_row 6 Green51Frame20.evidence6
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions7 : completions (model 7) = sites (additions 7) := by
  apply from_row 7 Green51Frame20.evidence7
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions8 : completions (model 8) = sites (additions 8) := by
  apply from_row 8 Green51Frame20.evidence8
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions9 : completions (model 9) = sites (additions 9) := by
  apply from_row 9 Green51Frame20.evidence9
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions10 : completions (model 10) = sites (additions 10) := by
  apply from_row 10 Green51Frame20.evidence10
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions11 : completions (model 11) = sites (additions 11) := by
  apply from_row 11 Green51Frame20.evidence11
  all_goals decide +kernel

end Green51CompletionModels
#print axioms Green51CompletionModels.completions6
#print axioms Green51CompletionModels.completions7
#print axioms Green51CompletionModels.completions8
#print axioms Green51CompletionModels.completions9
#print axioms Green51CompletionModels.completions10
#print axioms Green51CompletionModels.completions11
