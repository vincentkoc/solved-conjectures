import SubprimeThreeRunScreenShape

/-! Certificates for cyclic run configurations of return length 17. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_1_1_9 (i : Slot) := screenChild 1 1 9 ⟨0,2,1,1,1,2⟩ ⟨0,2,1,1,1,2⟩ ⟨170,342,171,341,1,512⟩ false i

private theorem child_1_1_9_0 : test_1_1_9 0 = true := by decide +kernel

private theorem child_1_1_9_1 : test_1_1_9 1 = true := by decide +kernel

private theorem child_1_1_9_2 : test_1_1_9 2 = true := by decide +kernel

private theorem child_1_1_9_3 : test_1_1_9 3 = true := by decide +kernel

private theorem child_1_1_9_4 : test_1_1_9 4 = true := by decide +kernel

private theorem child_1_1_9_5 : test_1_1_9 5 = true := by decide +kernel

theorem certified_1_1_9 : SoundShape 1 1 9 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨0,2,1,1,1,2⟩) (C:=⟨170,342,171,341,1,512⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_1_9_0
  · exact child_1_1_9_1
  · exact child_1_1_9_2
  · exact child_1_1_9_3
  · exact child_1_1_9_4
  · exact child_1_1_9_5

private abbrev test_1_2_8 (i : Slot) := screenChild 1 2 8 ⟨0,2,1,1,1,2⟩ ⟨2,2,1,3,1,4⟩ ⟨86,170,85,171,1,256⟩ false i

private theorem child_1_2_8_0 : test_1_2_8 0 = true := by decide +kernel

private theorem child_1_2_8_1 : test_1_2_8 1 = true := by decide +kernel

private theorem child_1_2_8_2 : test_1_2_8 2 = true := by decide +kernel

private theorem child_1_2_8_3 : test_1_2_8 3 = true := by decide +kernel

private theorem child_1_2_8_4 : test_1_2_8 4 = true := by decide +kernel

private theorem child_1_2_8_5 : test_1_2_8 5 = true := by decide +kernel

theorem certified_1_2_8 : SoundShape 1 2 8 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,2,1,3,1,4⟩) (C:=⟨86,170,85,171,1,256⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_2_8_0
  · exact child_1_2_8_1
  · exact child_1_2_8_2
  · exact child_1_2_8_3
  · exact child_1_2_8_4
  · exact child_1_2_8_5

private abbrev test_1_3_7 (i : Slot) := screenChild 1 3 7 ⟨0,2,1,1,1,2⟩ ⟨2,6,3,5,1,8⟩ ⟨42,86,43,85,1,128⟩ false i

private theorem child_1_3_7_0 : test_1_3_7 0 = true := by decide +kernel

private theorem child_1_3_7_1 : test_1_3_7 1 = true := by decide +kernel

private theorem child_1_3_7_2 : test_1_3_7 2 = true := by decide +kernel

private theorem child_1_3_7_3 : test_1_3_7 3 = true := by decide +kernel

private theorem child_1_3_7_4 : test_1_3_7 4 = true := by decide +kernel

private theorem child_1_3_7_5 : test_1_3_7 5 = true := by decide +kernel

theorem certified_1_3_7 : SoundShape 1 3 7 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,6,3,5,1,8⟩) (C:=⟨42,86,43,85,1,128⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_3_7_0
  · exact child_1_3_7_1
  · exact child_1_3_7_2
  · exact child_1_3_7_3
  · exact child_1_3_7_4
  · exact child_1_3_7_5

private abbrev test_1_4_6 (i : Slot) := screenChild 1 4 6 ⟨0,2,1,1,1,2⟩ ⟨6,10,5,11,1,16⟩ ⟨22,42,21,43,1,64⟩ false i

private theorem child_1_4_6_0 : test_1_4_6 0 = true := by decide +kernel

private theorem child_1_4_6_1 : test_1_4_6 1 = true := by decide +kernel

private theorem child_1_4_6_2 : test_1_4_6 2 = true := by decide +kernel

private theorem child_1_4_6_3 : test_1_4_6 3 = true := by decide +kernel

private theorem child_1_4_6_4 : test_1_4_6 4 = true := by decide +kernel

private theorem child_1_4_6_5 : test_1_4_6 5 = true := by decide +kernel

theorem certified_1_4_6 : SoundShape 1 4 6 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨6,10,5,11,1,16⟩) (C:=⟨22,42,21,43,1,64⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_4_6_0
  · exact child_1_4_6_1
  · exact child_1_4_6_2
  · exact child_1_4_6_3
  · exact child_1_4_6_4
  · exact child_1_4_6_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_1_9
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_2_8
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_3_7
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_4_6
