import SubprimeThreeRunScreenShape

/-! Certificates for cyclic run configurations of return length 18. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_1_1_10 (i : Slot) := screenChild 1 1 10 ⟨0,2,1,1,1,2⟩ ⟨0,2,1,1,1,2⟩ ⟨342,682,341,683,1,1024⟩ true i

private theorem child_1_1_10_0 : test_1_1_10 0 = true := by decide +kernel

private theorem child_1_1_10_1 : test_1_1_10 1 = true := by decide +kernel

private theorem child_1_1_10_2 : test_1_1_10 2 = true := by decide +kernel

private theorem child_1_1_10_3 : test_1_1_10 3 = true := by decide +kernel

private theorem child_1_1_10_4 : test_1_1_10 4 = true := by decide +kernel

private theorem child_1_1_10_5 : test_1_1_10 5 = true := by decide +kernel

theorem certified_1_1_10 : SoundShape 1 1 10 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨0,2,1,1,1,2⟩) (C:=⟨342,682,341,683,1,1024⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_1_10_0
  · exact child_1_1_10_1
  · exact child_1_1_10_2
  · exact child_1_1_10_3
  · exact child_1_1_10_4
  · exact child_1_1_10_5

private abbrev test_1_2_9 (i : Slot) := screenChild 1 2 9 ⟨0,2,1,1,1,2⟩ ⟨2,2,1,3,1,4⟩ ⟨170,342,171,341,1,512⟩ true i

private theorem child_1_2_9_0 : test_1_2_9 0 = true := by decide +kernel

private theorem child_1_2_9_1 : test_1_2_9 1 = true := by decide +kernel

private theorem child_1_2_9_2 : test_1_2_9 2 = true := by decide +kernel

private theorem child_1_2_9_3 : test_1_2_9 3 = true := by decide +kernel

private theorem child_1_2_9_4 : test_1_2_9 4 = true := by decide +kernel

private theorem child_1_2_9_5 : test_1_2_9 5 = true := by decide +kernel

theorem certified_1_2_9 : SoundShape 1 2 9 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,2,1,3,1,4⟩) (C:=⟨170,342,171,341,1,512⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_2_9_0
  · exact child_1_2_9_1
  · exact child_1_2_9_2
  · exact child_1_2_9_3
  · exact child_1_2_9_4
  · exact child_1_2_9_5

private abbrev test_1_3_8 (i : Slot) := screenChild 1 3 8 ⟨0,2,1,1,1,2⟩ ⟨2,6,3,5,1,8⟩ ⟨86,170,85,171,1,256⟩ true i

private theorem child_1_3_8_0 : test_1_3_8 0 = true := by decide +kernel

private theorem child_1_3_8_1 : test_1_3_8 1 = true := by decide +kernel

private theorem child_1_3_8_2 : test_1_3_8 2 = true := by decide +kernel

private theorem child_1_3_8_3 : test_1_3_8 3 = true := by decide +kernel

private theorem child_1_3_8_4 : test_1_3_8 4 = true := by decide +kernel

private theorem child_1_3_8_5 : test_1_3_8 5 = true := by decide +kernel

theorem certified_1_3_8 : SoundShape 1 3 8 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,6,3,5,1,8⟩) (C:=⟨86,170,85,171,1,256⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_3_8_0
  · exact child_1_3_8_1
  · exact child_1_3_8_2
  · exact child_1_3_8_3
  · exact child_1_3_8_4
  · exact child_1_3_8_5

private abbrev test_1_4_7 (i : Slot) := screenChild 1 4 7 ⟨0,2,1,1,1,2⟩ ⟨6,10,5,11,1,16⟩ ⟨42,86,43,85,1,128⟩ true i

private theorem child_1_4_7_0 : test_1_4_7 0 = true := by decide +kernel

private theorem child_1_4_7_1 : test_1_4_7 1 = true := by decide +kernel

private theorem child_1_4_7_2 : test_1_4_7 2 = true := by decide +kernel

private theorem child_1_4_7_3 : test_1_4_7 3 = true := by decide +kernel

private theorem child_1_4_7_4 : test_1_4_7 4 = true := by decide +kernel

private theorem child_1_4_7_5 : test_1_4_7 5 = true := by decide +kernel

theorem certified_1_4_7 : SoundShape 1 4 7 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨6,10,5,11,1,16⟩) (C:=⟨42,86,43,85,1,128⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_4_7_0
  · exact child_1_4_7_1
  · exact child_1_4_7_2
  · exact child_1_4_7_3
  · exact child_1_4_7_4
  · exact child_1_4_7_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_1_10
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_2_9
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_3_8
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_4_7
