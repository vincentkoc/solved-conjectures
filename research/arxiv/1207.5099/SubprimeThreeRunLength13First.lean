import SubprimeThreeRunBlockCheck

/-! Checked three-run configurations of length 13 using fixed averaging matrices. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev test_1_1_5 (i : Slot) := fastChild 1 1 5 ⟨0,2,1,1,1,2⟩ ⟨0,2,1,1,1,2⟩ ⟨10,22,11,21,1,32⟩ false i

private theorem child_1_1_5_0 : test_1_1_5 0 = true := by decide +kernel

private theorem child_1_1_5_1 : test_1_1_5 1 = true := by decide +kernel

private theorem child_1_1_5_2 : test_1_1_5 2 = true := by decide +kernel

private theorem child_1_1_5_3 : test_1_1_5 3 = true := by decide +kernel

private theorem child_1_1_5_4 : test_1_1_5 4 = true := by decide +kernel

private theorem child_1_1_5_5 : test_1_1_5 5 = true := by decide +kernel

theorem shape_1_1_5 : checkShape 1 1 5 = true := by
  apply root_of_children (by decide +kernel)
  intro i
  apply checked_block (A:=⟨0,2,1,1,1,2⟩) (B:=⟨0,2,1,1,1,2⟩) (C:=⟨10,22,11,21,1,32⟩) (e:=false) rfl rfl rfl rfl
  fin_cases i
  · exact child_1_1_5_0
  · exact child_1_1_5_1
  · exact child_1_1_5_2
  · exact child_1_1_5_3
  · exact child_1_1_5_4
  · exact child_1_1_5_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.shape_1_1_5
