import SubprimeThreeRunScreenShape

/-! Certificates for cyclic run configurations of return length 18. -/

set_option pp.fullNames true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Arxiv.«1207.5099».ThreeRun

private abbrev test_4_4_4 (i : Slot) := screenChild 4 4 4 ⟨6,10,5,11,1,16⟩ ⟨6,10,5,11,1,16⟩ ⟨6,10,5,11,1,16⟩ true i

private theorem child_4_4_4_0 : test_4_4_4 0 = true := by decide +kernel

private theorem child_4_4_4_1 : test_4_4_4 1 = true := by decide +kernel

private theorem child_4_4_4_2 : test_4_4_4 2 = true := by decide +kernel

private theorem child_4_4_4_3 : test_4_4_4 3 = true := by decide +kernel

private theorem child_4_4_4_4 : test_4_4_4 4 = true := by decide +kernel

private theorem child_4_4_4_5 : test_4_4_4 5 = true := by decide +kernel

theorem certified_4_4_4 : SoundShape 4 4 4 := by
  apply certified_pairs (A:=⟨6,10,5,11,1,16⟩) (B:=⟨6,10,5,11,1,16⟩) (C:=⟨6,10,5,11,1,16⟩) (e:=true) rfl rfl rfl rfl (by decide +kernel)
  intro i
  apply screen_child
  fin_cases i
  · exact child_4_4_4_0
  · exact child_4_4_4_1
  · exact child_4_4_4_2
  · exact child_4_4_4_3
  · exact child_4_4_4_4
  · exact child_4_4_4_5

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_4_4_4
