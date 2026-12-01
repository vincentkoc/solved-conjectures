import SubprimeThreeRunScreenShape

/-! Certificates for cyclic run configurations of return length 16. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_1_5_4 (i : Slot) := screenChild 1 5 4 ⟨0,2,1,1,1,2⟩ ⟨10,22,11,21,1,32⟩ ⟨6,10,5,11,1,16⟩ true i

private theorem child_1_5_4_0 : test_1_5_4 0 = true := by decide +kernel

private theorem child_1_5_4_1 : test_1_5_4 1 = true := by decide +kernel

private theorem child_1_5_4_2 : test_1_5_4 2 = true := by decide +kernel

private theorem child_1_5_4_3 : test_1_5_4 3 = true := by decide +kernel

private theorem child_1_5_4_4 : test_1_5_4 4 = true := by decide +kernel

private theorem child_1_5_4_5 : test_1_5_4 5 = true := by decide +kernel

theorem certified_1_5_4 : SoundShape 1 5 4 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨10,22,11,21,1,32⟩) (C:=⟨6,10,5,11,1,16⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_5_4_0
  · exact child_1_5_4_1
  · exact child_1_5_4_2
  · exact child_1_5_4_3
  · exact child_1_5_4_4
  · exact child_1_5_4_5

private abbrev test_1_6_3 (i : Slot) := screenChild 1 6 3 ⟨0,2,1,1,1,2⟩ ⟨22,42,21,43,1,64⟩ ⟨2,6,3,5,1,8⟩ true i

private theorem child_1_6_3_0 : test_1_6_3 0 = true := by decide +kernel

private theorem child_1_6_3_1 : test_1_6_3 1 = true := by decide +kernel

private theorem child_1_6_3_2 : test_1_6_3 2 = true := by decide +kernel

private theorem child_1_6_3_3 : test_1_6_3 3 = true := by decide +kernel

private theorem child_1_6_3_4 : test_1_6_3 4 = true := by decide +kernel

private theorem child_1_6_3_5 : test_1_6_3 5 = true := by decide +kernel

theorem certified_1_6_3 : SoundShape 1 6 3 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨22,42,21,43,1,64⟩) (C:=⟨2,6,3,5,1,8⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_6_3_0
  · exact child_1_6_3_1
  · exact child_1_6_3_2
  · exact child_1_6_3_3
  · exact child_1_6_3_4
  · exact child_1_6_3_5

private abbrev test_1_7_2 (i : Slot) := screenChild 1 7 2 ⟨0,2,1,1,1,2⟩ ⟨42,86,43,85,1,128⟩ ⟨2,2,1,3,1,4⟩ true i

private theorem child_1_7_2_0 : test_1_7_2 0 = true := by decide +kernel

private theorem child_1_7_2_1 : test_1_7_2 1 = true := by decide +kernel

private theorem child_1_7_2_2 : test_1_7_2 2 = true := by decide +kernel

private theorem child_1_7_2_3 : test_1_7_2 3 = true := by decide +kernel

private theorem child_1_7_2_4 : test_1_7_2 4 = true := by decide +kernel

private theorem child_1_7_2_5 : test_1_7_2 5 = true := by decide +kernel

theorem certified_1_7_2 : SoundShape 1 7 2 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨42,86,43,85,1,128⟩) (C:=⟨2,2,1,3,1,4⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_7_2_0
  · exact child_1_7_2_1
  · exact child_1_7_2_2
  · exact child_1_7_2_3
  · exact child_1_7_2_4
  · exact child_1_7_2_5

private abbrev test_2_2_6 (i : Slot) := screenChild 2 2 6 ⟨2,2,1,3,1,4⟩ ⟨2,2,1,3,1,4⟩ ⟨22,42,21,43,1,64⟩ true i

private theorem child_2_2_6_0 : test_2_2_6 0 = true := by decide +kernel

private theorem child_2_2_6_1 : test_2_2_6 1 = true := by decide +kernel

private theorem child_2_2_6_2 : test_2_2_6 2 = true := by decide +kernel

private theorem child_2_2_6_3 : test_2_2_6 3 = true := by decide +kernel

private theorem child_2_2_6_4 : test_2_2_6 4 = true := by decide +kernel

private theorem child_2_2_6_5 : test_2_2_6 5 = true := by decide +kernel

theorem certified_2_2_6 : SoundShape 2 2 6 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨2,2,1,3,1,4⟩) (C:=⟨22,42,21,43,1,64⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_2_6_0
  · exact child_2_2_6_1
  · exact child_2_2_6_2
  · exact child_2_2_6_3
  · exact child_2_2_6_4
  · exact child_2_2_6_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_5_4
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_6_3
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_7_2
#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_2_6
