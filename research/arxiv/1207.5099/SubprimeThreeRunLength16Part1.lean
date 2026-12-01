import SubprimeThreeRunScreenShape

/-! Certificates for cyclic run configurations of return length 16. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_1_1_8 (i : Slot) := screenChild 1 1 8 ⟨0,2,1,1,1,2⟩ ⟨0,2,1,1,1,2⟩ ⟨86,170,85,171,1,256⟩ true i

private theorem child_1_1_8_0 : test_1_1_8 0 = true := by decide +kernel

private theorem child_1_1_8_1 : test_1_1_8 1 = true := by decide +kernel

private theorem child_1_1_8_2 : test_1_1_8 2 = true := by decide +kernel

private theorem child_1_1_8_3 : test_1_1_8 3 = true := by decide +kernel

private theorem child_1_1_8_4 : test_1_1_8 4 = true := by decide +kernel

private theorem child_1_1_8_5 : test_1_1_8 5 = true := by decide +kernel

theorem certified_1_1_8 : SoundShape 1 1 8 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨0,2,1,1,1,2⟩) (C:=⟨86,170,85,171,1,256⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_1_8_0
  · exact child_1_1_8_1
  · exact child_1_1_8_2
  · exact child_1_1_8_3
  · exact child_1_1_8_4
  · exact child_1_1_8_5

private abbrev test_1_2_7 (i : Slot) := screenChild 1 2 7 ⟨0,2,1,1,1,2⟩ ⟨2,2,1,3,1,4⟩ ⟨42,86,43,85,1,128⟩ true i

private theorem child_1_2_7_0 : test_1_2_7 0 = true := by decide +kernel

private theorem child_1_2_7_1 : test_1_2_7 1 = true := by decide +kernel

private theorem child_1_2_7_2 : test_1_2_7 2 = true := by decide +kernel

private theorem child_1_2_7_3 : test_1_2_7 3 = true := by decide +kernel

private theorem child_1_2_7_4 : test_1_2_7 4 = true := by decide +kernel

private theorem child_1_2_7_5 : test_1_2_7 5 = true := by decide +kernel

theorem certified_1_2_7 : SoundShape 1 2 7 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,2,1,3,1,4⟩) (C:=⟨42,86,43,85,1,128⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_2_7_0
  · exact child_1_2_7_1
  · exact child_1_2_7_2
  · exact child_1_2_7_3
  · exact child_1_2_7_4
  · exact child_1_2_7_5

private abbrev test_1_3_6 (i : Slot) := screenChild 1 3 6 ⟨0,2,1,1,1,2⟩ ⟨2,6,3,5,1,8⟩ ⟨22,42,21,43,1,64⟩ true i

private theorem child_1_3_6_0 : test_1_3_6 0 = true := by decide +kernel

private theorem child_1_3_6_1 : test_1_3_6 1 = true := by decide +kernel

private theorem child_1_3_6_2 : test_1_3_6 2 = true := by decide +kernel

private theorem child_1_3_6_3 : test_1_3_6 3 = true := by decide +kernel

private theorem child_1_3_6_4 : test_1_3_6 4 = true := by decide +kernel

private theorem child_1_3_6_5 : test_1_3_6 5 = true := by decide +kernel

theorem certified_1_3_6 : SoundShape 1 3 6 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,6,3,5,1,8⟩) (C:=⟨22,42,21,43,1,64⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_3_6_0
  · exact child_1_3_6_1
  · exact child_1_3_6_2
  · exact child_1_3_6_3
  · exact child_1_3_6_4
  · exact child_1_3_6_5

private abbrev test_1_4_5 (i : Slot) := screenChild 1 4 5 ⟨0,2,1,1,1,2⟩ ⟨6,10,5,11,1,16⟩ ⟨10,22,11,21,1,32⟩ true i

private theorem child_1_4_5_0 : test_1_4_5 0 = true := by decide +kernel

private theorem child_1_4_5_1 : test_1_4_5 1 = true := by decide +kernel

private theorem child_1_4_5_2 : test_1_4_5 2 = true := by decide +kernel

private theorem child_1_4_5_3 : test_1_4_5 3 = true := by decide +kernel

private theorem child_1_4_5_4 : test_1_4_5 4 = true := by decide +kernel

private theorem child_1_4_5_5 : test_1_4_5 5 = true := by decide +kernel

theorem certified_1_4_5 : SoundShape 1 4 5 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨6,10,5,11,1,16⟩) (C:=⟨10,22,11,21,1,32⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_4_5_0
  · exact child_1_4_5_1
  · exact child_1_4_5_2
  · exact child_1_4_5_3
  · exact child_1_4_5_4
  · exact child_1_4_5_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_1_8
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_2_7
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_3_6
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_4_5
