import SubprimeThreeRunShape

/-! The cyclic representatives of three-run configurations of length 10. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem child_1_1_2_0 : childTest (slots 1 1 2) 0 = true := by decide +kernel

private theorem child_1_1_2_1 : childTest (slots 1 1 2) 1 = true := by decide +kernel

private theorem child_1_1_2_2 : childTest (slots 1 1 2) 2 = true := by decide +kernel

private theorem child_1_1_2_3 : childTest (slots 1 1 2) 3 = true := by decide +kernel

private theorem child_1_1_2_4 : childTest (slots 1 1 2) 4 = true := by decide +kernel

private theorem child_1_1_2_5 : childTest (slots 1 1 2) 5 = true := by decide +kernel

theorem shape_1_1_2 : checkShape 1 1 2 = true := by
  apply root_of_children (by decide +kernel)
  intro i
  fin_cases i
  · exact child_1_1_2_0
  · exact child_1_1_2_1
  · exact child_1_1_2_2
  · exact child_1_1_2_3
  · exact child_1_1_2_4
  · exact child_1_1_2_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.shape_1_1_2
