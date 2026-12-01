import SubprimeThreeRunScreenShape

/-! Certificates for cyclic run configurations of return length 15. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_1_1_7 (i : Slot) := screenChild 1 1 7 ⟨0,2,1,1,1,2⟩ ⟨0,2,1,1,1,2⟩ ⟨42,86,43,85,1,128⟩ false i

private theorem child_1_1_7_0 : test_1_1_7 0 = true := by decide +kernel

private theorem child_1_1_7_1 : test_1_1_7 1 = true := by decide +kernel

private theorem child_1_1_7_2 : test_1_1_7 2 = true := by decide +kernel

private theorem child_1_1_7_3 : test_1_1_7 3 = true := by decide +kernel

private theorem child_1_1_7_4 : test_1_1_7 4 = true := by decide +kernel

private theorem child_1_1_7_5 : test_1_1_7 5 = true := by decide +kernel

theorem certified_1_1_7 : SoundShape 1 1 7 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨0,2,1,1,1,2⟩) (C:=⟨42,86,43,85,1,128⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_1_7_0
  · exact child_1_1_7_1
  · exact child_1_1_7_2
  · exact child_1_1_7_3
  · exact child_1_1_7_4
  · exact child_1_1_7_5

private abbrev test_1_2_6 (i : Slot) := screenChild 1 2 6 ⟨0,2,1,1,1,2⟩ ⟨2,2,1,3,1,4⟩ ⟨22,42,21,43,1,64⟩ false i

private theorem child_1_2_6_0 : test_1_2_6 0 = true := by decide +kernel

private theorem child_1_2_6_1 : test_1_2_6 1 = true := by decide +kernel

private theorem child_1_2_6_2 : test_1_2_6 2 = true := by decide +kernel

private theorem child_1_2_6_3 : test_1_2_6 3 = true := by decide +kernel

private theorem child_1_2_6_4 : test_1_2_6 4 = true := by decide +kernel

private theorem child_1_2_6_5 : test_1_2_6 5 = true := by decide +kernel

theorem certified_1_2_6 : SoundShape 1 2 6 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,2,1,3,1,4⟩) (C:=⟨22,42,21,43,1,64⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_2_6_0
  · exact child_1_2_6_1
  · exact child_1_2_6_2
  · exact child_1_2_6_3
  · exact child_1_2_6_4
  · exact child_1_2_6_5

private abbrev test_1_3_5 (i : Slot) := screenChild 1 3 5 ⟨0,2,1,1,1,2⟩ ⟨2,6,3,5,1,8⟩ ⟨10,22,11,21,1,32⟩ false i

private theorem child_1_3_5_0 : test_1_3_5 0 = true := by decide +kernel

private theorem child_1_3_5_1 : test_1_3_5 1 = true := by decide +kernel

private theorem child_1_3_5_2 : test_1_3_5 2 = true := by decide +kernel

private theorem child_1_3_5_3 : test_1_3_5 3 = true := by decide +kernel

private theorem child_1_3_5_4 : test_1_3_5 4 = true := by decide +kernel

private theorem child_1_3_5_5 : test_1_3_5 5 = true := by decide +kernel

theorem certified_1_3_5 : SoundShape 1 3 5 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,6,3,5,1,8⟩) (C:=⟨10,22,11,21,1,32⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_3_5_0
  · exact child_1_3_5_1
  · exact child_1_3_5_2
  · exact child_1_3_5_3
  · exact child_1_3_5_4
  · exact child_1_3_5_5

private abbrev test_1_4_4 (i : Slot) := screenChild 1 4 4 ⟨0,2,1,1,1,2⟩ ⟨6,10,5,11,1,16⟩ ⟨6,10,5,11,1,16⟩ false i

private theorem child_1_4_4_0 : test_1_4_4 0 = true := by decide +kernel

private theorem child_1_4_4_1 : test_1_4_4 1 = true := by decide +kernel

private theorem child_1_4_4_2 : test_1_4_4 2 = true := by decide +kernel

private theorem child_1_4_4_3 : test_1_4_4 3 = true := by decide +kernel

private theorem child_1_4_4_4 : test_1_4_4 4 = true := by decide +kernel

private theorem child_1_4_4_5 : test_1_4_4 5 = true := by decide +kernel

theorem certified_1_4_4 : SoundShape 1 4 4 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨6,10,5,11,1,16⟩) (C:=⟨6,10,5,11,1,16⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_4_4_0
  · exact child_1_4_4_1
  · exact child_1_4_4_2
  · exact child_1_4_4_3
  · exact child_1_4_4_4
  · exact child_1_4_4_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_1_7
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_2_6
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_3_5
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_4_4
