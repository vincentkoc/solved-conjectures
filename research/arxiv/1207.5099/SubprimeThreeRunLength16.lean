import SubprimeThreeRunScreenShape
import SubprimeThreeRunLength16Part1
import SubprimeThreeRunLength16Part2

/-! Certificates for cyclic run configurations of return length 16. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_2_3_5 (i : Slot) := screenChild 2 3 5 ⟨2,2,1,3,1,4⟩ ⟨2,6,3,5,1,8⟩ ⟨10,22,11,21,1,32⟩ true i

private theorem child_2_3_5_0 : test_2_3_5 0 = true := by decide +kernel

private theorem child_2_3_5_1 : test_2_3_5 1 = true := by decide +kernel

private theorem child_2_3_5_2 : test_2_3_5 2 = true := by decide +kernel

private theorem child_2_3_5_3 : test_2_3_5 3 = true := by decide +kernel

private theorem child_2_3_5_4 : test_2_3_5 4 = true := by decide +kernel

private theorem child_2_3_5_5 : test_2_3_5 5 = true := by decide +kernel

theorem certified_2_3_5 : SoundShape 2 3 5 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨2,6,3,5,1,8⟩) (C:=⟨10,22,11,21,1,32⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_3_5_0
  · exact child_2_3_5_1
  · exact child_2_3_5_2
  · exact child_2_3_5_3
  · exact child_2_3_5_4
  · exact child_2_3_5_5

private abbrev test_2_4_4 (i : Slot) := screenChild 2 4 4 ⟨2,2,1,3,1,4⟩ ⟨6,10,5,11,1,16⟩ ⟨6,10,5,11,1,16⟩ true i

private theorem child_2_4_4_0 : test_2_4_4 0 = true := by decide +kernel

private theorem child_2_4_4_1 : test_2_4_4 1 = true := by decide +kernel

private theorem child_2_4_4_2 : test_2_4_4 2 = true := by decide +kernel

private theorem child_2_4_4_3 : test_2_4_4 3 = true := by decide +kernel

private theorem child_2_4_4_4 : test_2_4_4 4 = true := by decide +kernel

private theorem child_2_4_4_5 : test_2_4_4 5 = true := by decide +kernel

theorem certified_2_4_4 : SoundShape 2 4 4 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨6,10,5,11,1,16⟩) (C:=⟨6,10,5,11,1,16⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_4_4_0
  · exact child_2_4_4_1
  · exact child_2_4_4_2
  · exact child_2_4_4_3
  · exact child_2_4_4_4
  · exact child_2_4_4_5

private abbrev test_2_5_3 (i : Slot) := screenChild 2 5 3 ⟨2,2,1,3,1,4⟩ ⟨10,22,11,21,1,32⟩ ⟨2,6,3,5,1,8⟩ true i

private theorem child_2_5_3_0 : test_2_5_3 0 = true := by decide +kernel

private theorem child_2_5_3_1 : test_2_5_3 1 = true := by decide +kernel

private theorem child_2_5_3_2 : test_2_5_3 2 = true := by decide +kernel

private theorem child_2_5_3_3 : test_2_5_3 3 = true := by decide +kernel

private theorem child_2_5_3_4 : test_2_5_3 4 = true := by decide +kernel

private theorem child_2_5_3_5 : test_2_5_3 5 = true := by decide +kernel

theorem certified_2_5_3 : SoundShape 2 5 3 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨10,22,11,21,1,32⟩) (C:=⟨2,6,3,5,1,8⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_5_3_0
  · exact child_2_5_3_1
  · exact child_2_5_3_2
  · exact child_2_5_3_3
  · exact child_2_5_3_4
  · exact child_2_5_3_5

private abbrev test_3_3_4 (i : Slot) := screenChild 3 3 4 ⟨2,6,3,5,1,8⟩ ⟨2,6,3,5,1,8⟩ ⟨6,10,5,11,1,16⟩ true i

private theorem child_3_3_4_0 : test_3_3_4 0 = true := by decide +kernel

private theorem child_3_3_4_1 : test_3_3_4 1 = true := by decide +kernel

private theorem child_3_3_4_2 : test_3_3_4 2 = true := by decide +kernel

private theorem child_3_3_4_3 : test_3_3_4 3 = true := by decide +kernel

private theorem child_3_3_4_4 : test_3_3_4 4 = true := by decide +kernel

private theorem child_3_3_4_5 : test_3_3_4 5 = true := by decide +kernel

theorem certified_3_3_4 : SoundShape 3 3 4 := by
  apply certified_pairs (A:=⟨2,6,3,5,1,8⟩) (B:=⟨2,6,3,5,1,8⟩) (C:=⟨6,10,5,11,1,16⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_3_3_4_0
  · exact child_3_3_4_1
  · exact child_3_3_4_2
  · exact child_3_3_4_3
  · exact child_3_3_4_4
  · exact child_3_3_4_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_3_5
#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_4_4
#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_5_3
#print axioms Arxiv.«1207.5099».ThreeRun.certified_3_3_4
