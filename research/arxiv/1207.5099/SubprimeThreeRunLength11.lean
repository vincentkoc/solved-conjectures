import SubprimeThreeRunShape

/-! The cyclic representatives of three-run configurations of length 11. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem child_1_1_3_0 : childTest (slots 1 1 3) 0 = true := by decide +kernel

private theorem child_1_1_3_1 : childTest (slots 1 1 3) 1 = true := by decide +kernel

private theorem child_1_1_3_2 : childTest (slots 1 1 3) 2 = true := by decide +kernel

private theorem child_1_1_3_3 : childTest (slots 1 1 3) 3 = true := by decide +kernel

private theorem child_1_1_3_4 : childTest (slots 1 1 3) 4 = true := by decide +kernel

private theorem child_1_1_3_5 : childTest (slots 1 1 3) 5 = true := by decide +kernel

theorem shape_1_1_3 : checkShape 1 1 3 = true := by
  apply root_of_children (by decide +kernel)
  intro i
  fin_cases i
  · exact child_1_1_3_0
  · exact child_1_1_3_1
  · exact child_1_1_3_2
  · exact child_1_1_3_3
  · exact child_1_1_3_4
  · exact child_1_1_3_5

private theorem child_1_2_2_0 : childTest (slots 1 2 2) 0 = true := by decide +kernel

private theorem child_1_2_2_1 : childTest (slots 1 2 2) 1 = true := by decide +kernel

private theorem child_1_2_2_2 : childTest (slots 1 2 2) 2 = true := by decide +kernel

private theorem child_1_2_2_3 : childTest (slots 1 2 2) 3 = true := by decide +kernel

private theorem child_1_2_2_4 : childTest (slots 1 2 2) 4 = true := by decide +kernel

private theorem child_1_2_2_5 : childTest (slots 1 2 2) 5 = true := by decide +kernel

theorem shape_1_2_2 : checkShape 1 2 2 = true := by
  apply root_of_children (by decide +kernel)
  intro i
  fin_cases i
  · exact child_1_2_2_0
  · exact child_1_2_2_1
  · exact child_1_2_2_2
  · exact child_1_2_2_3
  · exact child_1_2_2_4
  · exact child_1_2_2_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.shape_1_1_3
#print axioms Arxiv.«1207.5099».ThreeRun.shape_1_2_2
