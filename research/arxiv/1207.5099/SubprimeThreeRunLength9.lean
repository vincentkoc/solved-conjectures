import SubprimeThreeRunShape

/-! The cyclic representatives of three-run configurations of length 9. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem child_1_1_1_0 : childTest (slots 1 1 1) 0 = true := by decide +kernel

private theorem child_1_1_1_1 : childTest (slots 1 1 1) 1 = true := by decide +kernel

private theorem child_1_1_1_2 : childTest (slots 1 1 1) 2 = true := by decide +kernel

private theorem child_1_1_1_3 : childTest (slots 1 1 1) 3 = true := by decide +kernel

private theorem child_1_1_1_4 : childTest (slots 1 1 1) 4 = true := by decide +kernel

private theorem child_1_1_1_5 : childTest (slots 1 1 1) 5 = true := by decide +kernel

theorem shape_1_1_1 : checkShape 1 1 1 = true := by
  apply root_of_children (by decide +kernel)
  intro i
  fin_cases i
  · exact child_1_1_1_0
  · exact child_1_1_1_1
  · exact child_1_1_1_2
  · exact child_1_1_1_3
  · exact child_1_1_1_4
  · exact child_1_1_1_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.shape_1_1_1
