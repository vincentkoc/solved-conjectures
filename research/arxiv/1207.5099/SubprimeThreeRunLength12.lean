import SubprimeThreeRunScreenShape
import SubprimeThreeRunScreenTwelveFirst

/-! Certificates for cyclic run configurations of return length 12. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_1_2_3 (i : Slot) := screenChild 1 2 3 ⟨0,2,1,1,1,2⟩ ⟨2,2,1,3,1,4⟩ ⟨2,6,3,5,1,8⟩ true i

private theorem child_1_2_3_0 : test_1_2_3 0 = true := by decide +kernel

private theorem child_1_2_3_1 : test_1_2_3 1 = true := by decide +kernel

private theorem child_1_2_3_2 : test_1_2_3 2 = true := by decide +kernel

private theorem child_1_2_3_3 : test_1_2_3 3 = true := by decide +kernel

private theorem child_1_2_3_4 : test_1_2_3 4 = true := by decide +kernel

private theorem child_1_2_3_5 : test_1_2_3 5 = true := by decide +kernel

theorem certified_1_2_3 : SoundShape 1 2 3 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,2,1,3,1,4⟩) (C:=⟨2,6,3,5,1,8⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_2_3_0
  · exact child_1_2_3_1
  · exact child_1_2_3_2
  · exact child_1_2_3_3
  · exact child_1_2_3_4
  · exact child_1_2_3_5

private abbrev test_1_3_2 (i : Slot) := screenChild 1 3 2 ⟨0,2,1,1,1,2⟩ ⟨2,6,3,5,1,8⟩ ⟨2,2,1,3,1,4⟩ true i

private theorem child_1_3_2_0 : test_1_3_2 0 = true := by decide +kernel

private theorem child_1_3_2_1 : test_1_3_2 1 = true := by decide +kernel

private theorem child_1_3_2_2 : test_1_3_2 2 = true := by decide +kernel

private theorem child_1_3_2_3 : test_1_3_2 3 = true := by decide +kernel

private theorem child_1_3_2_4 : test_1_3_2 4 = true := by decide +kernel

private theorem child_1_3_2_5 : test_1_3_2 5 = true := by decide +kernel

theorem certified_1_3_2 : SoundShape 1 3 2 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,6,3,5,1,8⟩) (C:=⟨2,2,1,3,1,4⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_3_2_0
  · exact child_1_3_2_1
  · exact child_1_3_2_2
  · exact child_1_3_2_3
  · exact child_1_3_2_4
  · exact child_1_3_2_5

private abbrev test_2_2_2 (i : Slot) := screenChild 2 2 2 ⟨2,2,1,3,1,4⟩ ⟨2,2,1,3,1,4⟩ ⟨2,2,1,3,1,4⟩ true i

private theorem child_2_2_2_0 : test_2_2_2 0 = true := by decide +kernel

private theorem child_2_2_2_1 : test_2_2_2 1 = true := by decide +kernel

private theorem child_2_2_2_2 : test_2_2_2 2 = true := by decide +kernel

private theorem child_2_2_2_3 : test_2_2_2 3 = true := by decide +kernel

private theorem child_2_2_2_4 : test_2_2_2 4 = true := by decide +kernel

private theorem child_2_2_2_5 : test_2_2_2 5 = true := by decide +kernel

theorem certified_2_2_2 : SoundShape 2 2 2 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨2,2,1,3,1,4⟩) (C:=⟨2,2,1,3,1,4⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_2_2_0
  · exact child_2_2_2_1
  · exact child_2_2_2_2
  · exact child_2_2_2_3
  · exact child_2_2_2_4
  · exact child_2_2_2_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_2_3
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_3_2
#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_2_2
