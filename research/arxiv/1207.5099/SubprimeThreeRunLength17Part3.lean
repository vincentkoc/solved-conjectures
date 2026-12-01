import SubprimeThreeRunScreenShape

/-! Certificates for cyclic run configurations of return length 17. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_2_2_7 (i : Slot) := screenChild 2 2 7 ⟨2,2,1,3,1,4⟩ ⟨2,2,1,3,1,4⟩ ⟨42,86,43,85,1,128⟩ false i

private theorem child_2_2_7_0 : test_2_2_7 0 = true := by decide +kernel

private theorem child_2_2_7_1 : test_2_2_7 1 = true := by decide +kernel

private theorem child_2_2_7_2 : test_2_2_7 2 = true := by decide +kernel

private theorem child_2_2_7_3 : test_2_2_7 3 = true := by decide +kernel

private theorem child_2_2_7_4 : test_2_2_7 4 = true := by decide +kernel

private theorem child_2_2_7_5 : test_2_2_7 5 = true := by decide +kernel

theorem certified_2_2_7 : SoundShape 2 2 7 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨2,2,1,3,1,4⟩) (C:=⟨42,86,43,85,1,128⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_2_7_0
  · exact child_2_2_7_1
  · exact child_2_2_7_2
  · exact child_2_2_7_3
  · exact child_2_2_7_4
  · exact child_2_2_7_5

private abbrev test_2_3_6 (i : Slot) := screenChild 2 3 6 ⟨2,2,1,3,1,4⟩ ⟨2,6,3,5,1,8⟩ ⟨22,42,21,43,1,64⟩ false i

private theorem child_2_3_6_0 : test_2_3_6 0 = true := by decide +kernel

private theorem child_2_3_6_1 : test_2_3_6 1 = true := by decide +kernel

private theorem child_2_3_6_2 : test_2_3_6 2 = true := by decide +kernel

private theorem child_2_3_6_3 : test_2_3_6 3 = true := by decide +kernel

private theorem child_2_3_6_4 : test_2_3_6 4 = true := by decide +kernel

private theorem child_2_3_6_5 : test_2_3_6 5 = true := by decide +kernel

theorem certified_2_3_6 : SoundShape 2 3 6 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨2,6,3,5,1,8⟩) (C:=⟨22,42,21,43,1,64⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_3_6_0
  · exact child_2_3_6_1
  · exact child_2_3_6_2
  · exact child_2_3_6_3
  · exact child_2_3_6_4
  · exact child_2_3_6_5

private abbrev test_2_4_5 (i : Slot) := screenChild 2 4 5 ⟨2,2,1,3,1,4⟩ ⟨6,10,5,11,1,16⟩ ⟨10,22,11,21,1,32⟩ false i

private theorem child_2_4_5_0 : test_2_4_5 0 = true := by decide +kernel

private theorem child_2_4_5_1 : test_2_4_5 1 = true := by decide +kernel

private theorem child_2_4_5_2 : test_2_4_5 2 = true := by decide +kernel

private theorem child_2_4_5_3 : test_2_4_5 3 = true := by decide +kernel

private theorem child_2_4_5_4 : test_2_4_5 4 = true := by decide +kernel

private theorem child_2_4_5_5 : test_2_4_5 5 = true := by decide +kernel

theorem certified_2_4_5 : SoundShape 2 4 5 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨6,10,5,11,1,16⟩) (C:=⟨10,22,11,21,1,32⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_4_5_0
  · exact child_2_4_5_1
  · exact child_2_4_5_2
  · exact child_2_4_5_3
  · exact child_2_4_5_4
  · exact child_2_4_5_5

private abbrev test_2_5_4 (i : Slot) := screenChild 2 5 4 ⟨2,2,1,3,1,4⟩ ⟨10,22,11,21,1,32⟩ ⟨6,10,5,11,1,16⟩ false i

private theorem child_2_5_4_0 : test_2_5_4 0 = true := by decide +kernel

private theorem child_2_5_4_1 : test_2_5_4 1 = true := by decide +kernel

private theorem child_2_5_4_2 : test_2_5_4 2 = true := by decide +kernel

private theorem child_2_5_4_3 : test_2_5_4 3 = true := by decide +kernel

private theorem child_2_5_4_4 : test_2_5_4 4 = true := by decide +kernel

private theorem child_2_5_4_5 : test_2_5_4 5 = true := by decide +kernel

theorem certified_2_5_4 : SoundShape 2 5 4 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨10,22,11,21,1,32⟩) (C:=⟨6,10,5,11,1,16⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_5_4_0
  · exact child_2_5_4_1
  · exact child_2_5_4_2
  · exact child_2_5_4_3
  · exact child_2_5_4_4
  · exact child_2_5_4_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_2_7
#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_3_6
#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_4_5
#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_5_4
