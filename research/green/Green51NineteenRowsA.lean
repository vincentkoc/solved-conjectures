import Green51CompletionTable
import Green51Frame20CasesA

/-! # Exact nineteen-point completions for frame rows 0–5 -/

open Green51FrameMaps Green51CompletionRows
namespace Green51CompletionModels

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000

set_option exponentiation.threshold 5000 in
theorem completions0 : completions (model 0) = sites (additions 0) := by
  apply from_row 0 Green51Frame20.evidence0
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions1 : completions (model 1) = sites (additions 1) := by
  apply from_row 1 Green51Frame20.evidence1
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions2 : completions (model 2) = sites (additions 2) := by
  apply from_row 2 Green51Frame20.evidence2
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions3 : completions (model 3) = sites (additions 3) := by
  apply from_row 3 Green51Frame20.evidence3
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions4 : completions (model 4) = sites (additions 4) := by
  apply from_row 4 Green51Frame20.evidence4
  all_goals decide +kernel

set_option exponentiation.threshold 5000 in
theorem completions5 : completions (model 5) = sites (additions 5) := by
  apply from_row 5 Green51Frame20.evidence5
  all_goals decide +kernel

end Green51CompletionModels
#print axioms Green51CompletionModels.completions0
#print axioms Green51CompletionModels.completions1
#print axioms Green51CompletionModels.completions2
#print axioms Green51CompletionModels.completions3
#print axioms Green51CompletionModels.completions4
#print axioms Green51CompletionModels.completions5
