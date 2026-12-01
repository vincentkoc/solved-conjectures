import SubprimeThreeRunScreenShape
import SubprimeThreeRunLength13First

/-! Certificates for cyclic run configurations of return length 13. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_1_2_4 (i : Slot) := screenChild 1 2 4 ⟨0,2,1,1,1,2⟩ ⟨2,2,1,3,1,4⟩ ⟨6,10,5,11,1,16⟩ false i

private theorem child_1_2_4_0 : test_1_2_4 0 = true := by decide +kernel

private theorem child_1_2_4_1 : test_1_2_4 1 = true := by decide +kernel

private theorem child_1_2_4_2 : test_1_2_4 2 = true := by decide +kernel

private theorem child_1_2_4_3 : test_1_2_4 3 = true := by decide +kernel

private theorem child_1_2_4_4 : test_1_2_4 4 = true := by decide +kernel

private theorem child_1_2_4_5 : test_1_2_4 5 = true := by decide +kernel

theorem certified_1_2_4 : SoundShape 1 2 4 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,2,1,3,1,4⟩) (C:=⟨6,10,5,11,1,16⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_2_4_0
  · exact child_1_2_4_1
  · exact child_1_2_4_2
  · exact child_1_2_4_3
  · exact child_1_2_4_4
  · exact child_1_2_4_5

private abbrev test_1_3_3 (i : Slot) := screenChild 1 3 3 ⟨0,2,1,1,1,2⟩ ⟨2,6,3,5,1,8⟩ ⟨2,6,3,5,1,8⟩ false i

private theorem child_1_3_3_0 : test_1_3_3 0 = true := by decide +kernel

private theorem child_1_3_3_1 : test_1_3_3 1 = true := by decide +kernel

private theorem child_1_3_3_2 : test_1_3_3 2 = true := by decide +kernel

private theorem child_1_3_3_3 : test_1_3_3 3 = true := by decide +kernel

private theorem child_1_3_3_4 : test_1_3_3 4 = true := by decide +kernel

private theorem child_1_3_3_5 : test_1_3_3 5 = true := by decide +kernel

theorem certified_1_3_3 : SoundShape 1 3 3 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨2,6,3,5,1,8⟩) (C:=⟨2,6,3,5,1,8⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_3_3_0
  · exact child_1_3_3_1
  · exact child_1_3_3_2
  · exact child_1_3_3_3
  · exact child_1_3_3_4
  · exact child_1_3_3_5

private abbrev test_1_4_2 (i : Slot) := screenChild 1 4 2 ⟨0,2,1,1,1,2⟩ ⟨6,10,5,11,1,16⟩ ⟨2,2,1,3,1,4⟩ false i

private theorem child_1_4_2_0 : test_1_4_2 0 = true := by decide +kernel

private theorem child_1_4_2_1 : test_1_4_2 1 = true := by decide +kernel

private theorem child_1_4_2_2 : test_1_4_2 2 = true := by decide +kernel

private theorem child_1_4_2_3 : test_1_4_2 3 = true := by decide +kernel

private theorem child_1_4_2_4 : test_1_4_2 4 = true := by decide +kernel

private theorem child_1_4_2_5 : test_1_4_2 5 = true := by decide +kernel

theorem certified_1_4_2 : SoundShape 1 4 2 := by
  apply certified_pairs (A:=⟨0,2,1,1,1,2⟩) (B:=⟨6,10,5,11,1,16⟩) (C:=⟨2,2,1,3,1,4⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_1_4_2_0
  · exact child_1_4_2_1
  · exact child_1_4_2_2
  · exact child_1_4_2_3
  · exact child_1_4_2_4
  · exact child_1_4_2_5

private abbrev test_2_2_3 (i : Slot) := screenChild 2 2 3 ⟨2,2,1,3,1,4⟩ ⟨2,2,1,3,1,4⟩ ⟨2,6,3,5,1,8⟩ false i

private theorem child_2_2_3_0 : test_2_2_3 0 = true := by decide +kernel

private theorem child_2_2_3_1 : test_2_2_3 1 = true := by decide +kernel

private theorem child_2_2_3_2 : test_2_2_3 2 = true := by decide +kernel

private theorem child_2_2_3_3 : test_2_2_3 3 = true := by decide +kernel

private theorem child_2_2_3_4 : test_2_2_3 4 = true := by decide +kernel

private theorem child_2_2_3_5 : test_2_2_3 5 = true := by decide +kernel

theorem certified_2_2_3 : SoundShape 2 2 3 := by
  apply certified_pairs (A:=⟨2,2,1,3,1,4⟩) (B:=⟨2,2,1,3,1,4⟩) (C:=⟨2,6,3,5,1,8⟩) (e:=false) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_2_2_3_0
  · exact child_2_2_3_1
  · exact child_2_2_3_2
  · exact child_2_2_3_3
  · exact child_2_2_3_4
  · exact child_2_2_3_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_2_4
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_3_3
#print axioms Arxiv.«1207.5099».ThreeRun.certified_1_4_2
#print axioms Arxiv.«1207.5099».ThreeRun.certified_2_2_3
