import SubprimeThreeRunScreenShape

/-! Certificates for cyclic run configurations of return length 17. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_1_5_5 (i : Slot) := screenChild 1 5 5 ⟨0,2,1,1,1,2⟩ ⟨10,22,11,21,1,32⟩ ⟨10,22,11,21,1,32⟩ false i

private theorem child_1_5_5_0 : test_1_5_5 0 = true := by decide +kernel

private theorem child_1_5_5_1 : test_1_5_5 1 = true := by decide +kernel

private theorem child_1_5_5_2 : test_1_5_5 2 = true := by decide +kernel

private theorem child_1_5_5_3 : test_1_5_5 3 = true := by decide +kernel

private theorem child_1_5_5_4 : test_1_5_5 4 = true := by decide +kernel

private theorem child_1_5_5_5 : test_1_5_5 5 = true := by decide +kernel

theorem certified_1_5_5 : SoundShape 1 5 5 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨10,22,11,21,1,32⟩) (C:=⟨10,22,11,21,1,32⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_5_5_0
  · exact child_1_5_5_1
  · exact child_1_5_5_2
  · exact child_1_5_5_3
  · exact child_1_5_5_4
  · exact child_1_5_5_5

private abbrev test_1_6_4 (i : Slot) := screenChild 1 6 4 ⟨0,2,1,1,1,2⟩ ⟨22,42,21,43,1,64⟩ ⟨6,10,5,11,1,16⟩ false i

private theorem child_1_6_4_0 : test_1_6_4 0 = true := by decide +kernel

private theorem child_1_6_4_1 : test_1_6_4 1 = true := by decide +kernel

private theorem child_1_6_4_2 : test_1_6_4 2 = true := by decide +kernel

private theorem child_1_6_4_3 : test_1_6_4 3 = true := by decide +kernel

private theorem child_1_6_4_4 : test_1_6_4 4 = true := by decide +kernel

private theorem child_1_6_4_5 : test_1_6_4 5 = true := by decide +kernel

theorem certified_1_6_4 : SoundShape 1 6 4 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨22,42,21,43,1,64⟩) (C:=⟨6,10,5,11,1,16⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_6_4_0
  · exact child_1_6_4_1
  · exact child_1_6_4_2
  · exact child_1_6_4_3
  · exact child_1_6_4_4
  · exact child_1_6_4_5

private abbrev test_1_7_3 (i : Slot) := screenChild 1 7 3 ⟨0,2,1,1,1,2⟩ ⟨42,86,43,85,1,128⟩ ⟨2,6,3,5,1,8⟩ false i

private theorem child_1_7_3_0 : test_1_7_3 0 = true := by decide +kernel

private theorem child_1_7_3_1 : test_1_7_3 1 = true := by decide +kernel

private theorem child_1_7_3_2 : test_1_7_3 2 = true := by decide +kernel

private theorem child_1_7_3_3 : test_1_7_3 3 = true := by decide +kernel

private theorem child_1_7_3_4 : test_1_7_3 4 = true := by decide +kernel

private theorem child_1_7_3_5 : test_1_7_3 5 = true := by decide +kernel

theorem certified_1_7_3 : SoundShape 1 7 3 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨42,86,43,85,1,128⟩) (C:=⟨2,6,3,5,1,8⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_7_3_0
  · exact child_1_7_3_1
  · exact child_1_7_3_2
  · exact child_1_7_3_3
  · exact child_1_7_3_4
  · exact child_1_7_3_5

private abbrev test_1_8_2 (i : Slot) := screenChild 1 8 2 ⟨0,2,1,1,1,2⟩ ⟨86,170,85,171,1,256⟩ ⟨2,2,1,3,1,4⟩ false i

private theorem child_1_8_2_0 : test_1_8_2 0 = true := by decide +kernel

private theorem child_1_8_2_1 : test_1_8_2 1 = true := by decide +kernel

private theorem child_1_8_2_2 : test_1_8_2 2 = true := by decide +kernel

private theorem child_1_8_2_3 : test_1_8_2 3 = true := by decide +kernel

private theorem child_1_8_2_4 : test_1_8_2 4 = true := by decide +kernel

private theorem child_1_8_2_5 : test_1_8_2 5 = true := by decide +kernel

theorem certified_1_8_2 : SoundShape 1 8 2 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨86,170,85,171,1,256⟩) (C:=⟨2,2,1,3,1,4⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_8_2_0
  · exact child_1_8_2_1
  · exact child_1_8_2_2
  · exact child_1_8_2_3
  · exact child_1_8_2_4
  · exact child_1_8_2_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_5_5
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_6_4
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_7_3
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_8_2
