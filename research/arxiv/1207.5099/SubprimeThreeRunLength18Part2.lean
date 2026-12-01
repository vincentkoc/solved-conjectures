import SubprimeThreeRunScreenShape

/-! Certificates for cyclic run configurations of return length 18. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_1_5_6 (i : Slot) := screenChild 1 5 6 ⟨0,2,1,1,1,2⟩ ⟨10,22,11,21,1,32⟩ ⟨22,42,21,43,1,64⟩ true i

private theorem child_1_5_6_0 : test_1_5_6 0 = true := by decide +kernel

private theorem child_1_5_6_1 : test_1_5_6 1 = true := by decide +kernel

private theorem child_1_5_6_2 : test_1_5_6 2 = true := by decide +kernel

private theorem child_1_5_6_3 : test_1_5_6 3 = true := by decide +kernel

private theorem child_1_5_6_4 : test_1_5_6 4 = true := by decide +kernel

private theorem child_1_5_6_5 : test_1_5_6 5 = true := by decide +kernel

theorem certified_1_5_6 : SoundShape 1 5 6 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨10,22,11,21,1,32⟩) (C:=⟨22,42,21,43,1,64⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_5_6_0
  · exact child_1_5_6_1
  · exact child_1_5_6_2
  · exact child_1_5_6_3
  · exact child_1_5_6_4
  · exact child_1_5_6_5

private abbrev test_1_6_5 (i : Slot) := screenChild 1 6 5 ⟨0,2,1,1,1,2⟩ ⟨22,42,21,43,1,64⟩ ⟨10,22,11,21,1,32⟩ true i

private theorem child_1_6_5_0 : test_1_6_5 0 = true := by decide +kernel

private theorem child_1_6_5_1 : test_1_6_5 1 = true := by decide +kernel

private theorem child_1_6_5_2 : test_1_6_5 2 = true := by decide +kernel

private theorem child_1_6_5_3 : test_1_6_5 3 = true := by decide +kernel

private theorem child_1_6_5_4 : test_1_6_5 4 = true := by decide +kernel

private theorem child_1_6_5_5 : test_1_6_5 5 = true := by decide +kernel

theorem certified_1_6_5 : SoundShape 1 6 5 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨22,42,21,43,1,64⟩) (C:=⟨10,22,11,21,1,32⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_6_5_0
  · exact child_1_6_5_1
  · exact child_1_6_5_2
  · exact child_1_6_5_3
  · exact child_1_6_5_4
  · exact child_1_6_5_5

private abbrev test_1_7_4 (i : Slot) := screenChild 1 7 4 ⟨0,2,1,1,1,2⟩ ⟨42,86,43,85,1,128⟩ ⟨6,10,5,11,1,16⟩ true i

private theorem child_1_7_4_0 : test_1_7_4 0 = true := by decide +kernel

private theorem child_1_7_4_1 : test_1_7_4 1 = true := by decide +kernel

private theorem child_1_7_4_2 : test_1_7_4 2 = true := by decide +kernel

private theorem child_1_7_4_3 : test_1_7_4 3 = true := by decide +kernel

private theorem child_1_7_4_4 : test_1_7_4 4 = true := by decide +kernel

private theorem child_1_7_4_5 : test_1_7_4 5 = true := by decide +kernel

theorem certified_1_7_4 : SoundShape 1 7 4 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨42,86,43,85,1,128⟩) (C:=⟨6,10,5,11,1,16⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_7_4_0
  · exact child_1_7_4_1
  · exact child_1_7_4_2
  · exact child_1_7_4_3
  · exact child_1_7_4_4
  · exact child_1_7_4_5

private abbrev test_1_8_3 (i : Slot) := screenChild 1 8 3 ⟨0,2,1,1,1,2⟩ ⟨86,170,85,171,1,256⟩ ⟨2,6,3,5,1,8⟩ true i

private theorem child_1_8_3_0 : test_1_8_3 0 = true := by decide +kernel

private theorem child_1_8_3_1 : test_1_8_3 1 = true := by decide +kernel

private theorem child_1_8_3_2 : test_1_8_3 2 = true := by decide +kernel

private theorem child_1_8_3_3 : test_1_8_3 3 = true := by decide +kernel

private theorem child_1_8_3_4 : test_1_8_3 4 = true := by decide +kernel

private theorem child_1_8_3_5 : test_1_8_3 5 = true := by decide +kernel

theorem certified_1_8_3 : SoundShape 1 8 3 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨86,170,85,171,1,256⟩) (C:=⟨2,6,3,5,1,8⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_8_3_0
  · exact child_1_8_3_1
  · exact child_1_8_3_2
  · exact child_1_8_3_3
  · exact child_1_8_3_4
  · exact child_1_8_3_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_5_6
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_6_5
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_7_4
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_8_3
