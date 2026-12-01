import SubprimeThreeRunScreenShape

/-! Certificates for cyclic run configurations of return length 18. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_2_5_5 (i : Slot) := screenChild 2 5 5 ⟨2,2,1,3,1,4⟩ ⟨10,22,11,21,1,32⟩ ⟨10,22,11,21,1,32⟩ true i

private theorem child_2_5_5_0 : test_2_5_5 0 = true := by decide +kernel

private theorem child_2_5_5_1 : test_2_5_5 1 = true := by decide +kernel

private theorem child_2_5_5_2 : test_2_5_5 2 = true := by decide +kernel

private theorem child_2_5_5_3 : test_2_5_5 3 = true := by decide +kernel

private theorem child_2_5_5_4 : test_2_5_5 4 = true := by decide +kernel

private theorem child_2_5_5_5 : test_2_5_5 5 = true := by decide +kernel

theorem certified_2_5_5 : SoundShape 2 5 5 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨10,22,11,21,1,32⟩) (C:=⟨10,22,11,21,1,32⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_5_5_0
  · exact child_2_5_5_1
  · exact child_2_5_5_2
  · exact child_2_5_5_3
  · exact child_2_5_5_4
  · exact child_2_5_5_5

private abbrev test_2_6_4 (i : Slot) := screenChild 2 6 4 ⟨2,2,1,3,1,4⟩ ⟨22,42,21,43,1,64⟩ ⟨6,10,5,11,1,16⟩ true i

private theorem child_2_6_4_0 : test_2_6_4 0 = true := by decide +kernel

private theorem child_2_6_4_1 : test_2_6_4 1 = true := by decide +kernel

private theorem child_2_6_4_2 : test_2_6_4 2 = true := by decide +kernel

private theorem child_2_6_4_3 : test_2_6_4 3 = true := by decide +kernel

private theorem child_2_6_4_4 : test_2_6_4 4 = true := by decide +kernel

private theorem child_2_6_4_5 : test_2_6_4 5 = true := by decide +kernel

theorem certified_2_6_4 : SoundShape 2 6 4 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨22,42,21,43,1,64⟩) (C:=⟨6,10,5,11,1,16⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_6_4_0
  · exact child_2_6_4_1
  · exact child_2_6_4_2
  · exact child_2_6_4_3
  · exact child_2_6_4_4
  · exact child_2_6_4_5

private abbrev test_2_7_3 (i : Slot) := screenChild 2 7 3 ⟨2,2,1,3,1,4⟩ ⟨42,86,43,85,1,128⟩ ⟨2,6,3,5,1,8⟩ true i

private theorem child_2_7_3_0 : test_2_7_3 0 = true := by decide +kernel

private theorem child_2_7_3_1 : test_2_7_3 1 = true := by decide +kernel

private theorem child_2_7_3_2 : test_2_7_3 2 = true := by decide +kernel

private theorem child_2_7_3_3 : test_2_7_3 3 = true := by decide +kernel

private theorem child_2_7_3_4 : test_2_7_3 4 = true := by decide +kernel

private theorem child_2_7_3_5 : test_2_7_3 5 = true := by decide +kernel

theorem certified_2_7_3 : SoundShape 2 7 3 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨42,86,43,85,1,128⟩) (C:=⟨2,6,3,5,1,8⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_7_3_0
  · exact child_2_7_3_1
  · exact child_2_7_3_2
  · exact child_2_7_3_3
  · exact child_2_7_3_4
  · exact child_2_7_3_5

private abbrev test_3_3_6 (i : Slot) := screenChild 3 3 6 ⟨2,6,3,5,1,8⟩ ⟨2,6,3,5,1,8⟩ ⟨22,42,21,43,1,64⟩ true i

private theorem child_3_3_6_0 : test_3_3_6 0 = true := by decide +kernel

private theorem child_3_3_6_1 : test_3_3_6 1 = true := by decide +kernel

private theorem child_3_3_6_2 : test_3_3_6 2 = true := by decide +kernel

private theorem child_3_3_6_3 : test_3_3_6 3 = true := by decide +kernel

private theorem child_3_3_6_4 : test_3_3_6 4 = true := by decide +kernel

private theorem child_3_3_6_5 : test_3_3_6 5 = true := by decide +kernel

theorem certified_3_3_6 : SoundShape 3 3 6 := by
  apply certified_pairs (A:=⟨2,6,3,5,1,8⟩) (B:=⟨2,6,3,5,1,8⟩) (C:=⟨22,42,21,43,1,64⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_3_3_6_0
  · exact child_3_3_6_1
  · exact child_3_3_6_2
  · exact child_3_3_6_3
  · exact child_3_3_6_4
  · exact child_3_3_6_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_5_5
#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_6_4
#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_7_3
#print axioms Arxiv.«1207.5099».ThreeRun.certified_3_3_6
