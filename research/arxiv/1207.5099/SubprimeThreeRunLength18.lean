import SubprimeThreeRunScreenShape
import SubprimeThreeRunScreenEighteenLast
import SubprimeThreeRunLength18Part1
import SubprimeThreeRunLength18Part2
import SubprimeThreeRunLength18Part3
import SubprimeThreeRunLength18Part4

/-! Certificates for cyclic run configurations of return length 18. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_3_4_5 (i : Slot) := screenChild 3 4 5 ⟨2,6,3,5,1,8⟩ ⟨6,10,5,11,1,16⟩ ⟨10,22,11,21,1,32⟩ true i

private theorem child_3_4_5_0 : test_3_4_5 0 = true := by decide +kernel

private theorem child_3_4_5_1 : test_3_4_5 1 = true := by decide +kernel

private theorem child_3_4_5_2 : test_3_4_5 2 = true := by decide +kernel

private theorem child_3_4_5_3 : test_3_4_5 3 = true := by decide +kernel

private theorem child_3_4_5_4 : test_3_4_5 4 = true := by decide +kernel

private theorem child_3_4_5_5 : test_3_4_5 5 = true := by decide +kernel

theorem certified_3_4_5 : SoundShape 3 4 5 := by
  apply certified_pairs (A:=⟨2,6,3,5,1,8⟩) (B:=⟨6,10,5,11,1,16⟩) (C:=⟨10,22,11,21,1,32⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_3_4_5_0
  · exact child_3_4_5_1
  · exact child_3_4_5_2
  · exact child_3_4_5_3
  · exact child_3_4_5_4
  · exact child_3_4_5_5

private abbrev test_3_5_4 (i : Slot) := screenChild 3 5 4 ⟨2,6,3,5,1,8⟩ ⟨10,22,11,21,1,32⟩ ⟨6,10,5,11,1,16⟩ true i

private theorem child_3_5_4_0 : test_3_5_4 0 = true := by decide +kernel

private theorem child_3_5_4_1 : test_3_5_4 1 = true := by decide +kernel

private theorem child_3_5_4_2 : test_3_5_4 2 = true := by decide +kernel

private theorem child_3_5_4_3 : test_3_5_4 3 = true := by decide +kernel

private theorem child_3_5_4_4 : test_3_5_4 4 = true := by decide +kernel

private theorem child_3_5_4_5 : test_3_5_4 5 = true := by decide +kernel

theorem certified_3_5_4 : SoundShape 3 5 4 := by
  apply certified_pairs (A:=⟨2,6,3,5,1,8⟩) (B:=⟨10,22,11,21,1,32⟩) (C:=⟨6,10,5,11,1,16⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_3_5_4_0
  · exact child_3_5_4_1
  · exact child_3_5_4_2
  · exact child_3_5_4_3
  · exact child_3_5_4_4
  · exact child_3_5_4_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_3_4_5
#print axioms Arxiv.«1207.5099».ThreeRun.certified_3_5_4
