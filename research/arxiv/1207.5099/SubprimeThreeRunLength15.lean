import SubprimeThreeRunScreenShape
import SubprimeThreeRunLength15Part1
import SubprimeThreeRunLength15Part2

/-! Certificates for cyclic run configurations of return length 15. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_2_4_3 (i : Slot) := screenChild 2 4 3 ⟨2,2,1,3,1,4⟩ ⟨6,10,5,11,1,16⟩ ⟨2,6,3,5,1,8⟩ false i

private theorem child_2_4_3_0 : test_2_4_3 0 = true := by decide +kernel

private theorem child_2_4_3_1 : test_2_4_3 1 = true := by decide +kernel

private theorem child_2_4_3_2 : test_2_4_3 2 = true := by decide +kernel

private theorem child_2_4_3_3 : test_2_4_3 3 = true := by decide +kernel

private theorem child_2_4_3_4 : test_2_4_3 4 = true := by decide +kernel

private theorem child_2_4_3_5 : test_2_4_3 5 = true := by decide +kernel

theorem certified_2_4_3 : SoundShape 2 4 3 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨6,10,5,11,1,16⟩) (C:=⟨2,6,3,5,1,8⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_4_3_0
  · exact child_2_4_3_1
  · exact child_2_4_3_2
  · exact child_2_4_3_3
  · exact child_2_4_3_4
  · exact child_2_4_3_5

private abbrev test_3_3_3 (i : Slot) := screenChild 3 3 3 ⟨2,6,3,5,1,8⟩ ⟨2,6,3,5,1,8⟩ ⟨2,6,3,5,1,8⟩ false i

private theorem child_3_3_3_0 : test_3_3_3 0 = true := by decide +kernel

private theorem child_3_3_3_1 : test_3_3_3 1 = true := by decide +kernel

private theorem child_3_3_3_2 : test_3_3_3 2 = true := by decide +kernel

private theorem child_3_3_3_3 : test_3_3_3 3 = true := by decide +kernel

private theorem child_3_3_3_4 : test_3_3_3 4 = true := by decide +kernel

private theorem child_3_3_3_5 : test_3_3_3 5 = true := by decide +kernel

theorem certified_3_3_3 : SoundShape 3 3 3 := by
  apply certified_pairs (A:=⟨2,6,3,5,1,8⟩) (B:=⟨2,6,3,5,1,8⟩) (C:=⟨2,6,3,5,1,8⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_3_3_3_0
  · exact child_3_3_3_1
  · exact child_3_3_3_2
  · exact child_3_3_3_3
  · exact child_3_3_3_4
  · exact child_3_3_3_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_4_3
#print axioms Arxiv.«1207.5099».ThreeRun.certified_3_3_3
