import Green51CompletionTable
import Green51Frame20CasesC

/-! # Exact nineteen-point completions for frame rows 12–17 -/

open Green51FrameMaps Green51CompletionRows
namespace Green51CompletionModels

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000

set_option exponentiation.threshold 5000 in
theorem completions12 : completions (model 12) = sites (additions 12) := by
  apply from_row 12 Green51Frame20.evidence12
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions13 : completions (model 13) = sites (additions 13) := by
  apply from_row 13 Green51Frame20.evidence13
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions14 : completions (model 14) = sites (additions 14) := by
  apply from_row 14 Green51Frame20.evidence14
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions15 : completions (model 15) = sites (additions 15) := by
  apply from_row 15 Green51Frame20.evidence15
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions16 : completions (model 16) = sites (additions 16) := by
  apply from_row 16 Green51Frame20.evidence16
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions17 : completions (model 17) = sites (additions 17) := by
  apply from_row 17 Green51Frame20.evidence17
  all_goals decide +kernel

end Green51CompletionModels
#print axioms Green51CompletionModels.completions12
#print axioms Green51CompletionModels.completions13
#print axioms Green51CompletionModels.completions14
#print axioms Green51CompletionModels.completions15
#print axioms Green51CompletionModels.completions16
#print axioms Green51CompletionModels.completions17
