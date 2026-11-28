import Green51Frame14CasesA
import Green51Frame15CasesA
import Green51Frame16CasesA
import Green51Frame16CasesB
import Green51Frame17CasesA
import Green51Frame17CasesB
import Green51Frame18CasesA
import Green51Frame18CasesB
import Green51Frame18CasesC
import Green51Frame19CasesA
import Green51Frame19CasesB
import Green51Frame19CasesC
import Green51Frame19CasesD
import Green51Frame19CasesE
import Green51Frame20CasesA
import Green51Frame20CasesB
import Green51Frame20CasesC
import Green51Frame20CasesD

/-! # Exhaustion of frame extensions from thirteen through twenty sites -/

open Green51FrameExtension Green51FrameRows Green51FrameCatalogue
namespace Green51FrameExhaustion

theorem at14 : Covers 14 (nextSets (models 1)) := by
  apply extend (by decide) initial
  intro i
  change Fin 1 at i
  fin_cases i
  · exact Green51Frame14.case0

theorem at15 : Covers 15 (nextSets (models 2)) := by
  apply extend (by decide) at14
  intro i
  change Fin 4 at i
  fin_cases i
  · exact Green51Frame15.case0
  · exact Green51Frame15.case1
  · exact Green51Frame15.case2
  · exact Green51Frame15.case3

theorem at16 : Covers 16 (nextSets (models 3)) := by
  apply extend (by decide) at15
  intro i
  change Fin 7 at i
  fin_cases i
  · exact Green51Frame16.case0
  · exact Green51Frame16.case1
  · exact Green51Frame16.case2
  · exact Green51Frame16.case3
  · exact Green51Frame16.case4
  · exact Green51Frame16.case5
  · exact Green51Frame16.case6

theorem at17 : Covers 17 (nextSets (models 4)) := by
  apply extend (by decide) at16
  intro i
  change Fin 10 at i
  fin_cases i
  · exact Green51Frame17.case0
  · exact Green51Frame17.case1
  · exact Green51Frame17.case2
  · exact Green51Frame17.case3
  · exact Green51Frame17.case4
  · exact Green51Frame17.case5
  · exact Green51Frame17.case6
  · exact Green51Frame17.case7
  · exact Green51Frame17.case8
  · exact Green51Frame17.case9

theorem at18 : Covers 18 (nextSets (models 5)) := by
  apply extend (by decide) at17
  intro i
  change Fin 14 at i
  fin_cases i
  · exact Green51Frame18.case0
  · exact Green51Frame18.case1
  · exact Green51Frame18.case2
  · exact Green51Frame18.case3
  · exact Green51Frame18.case4
  · exact Green51Frame18.case5
  · exact Green51Frame18.case6
  · exact Green51Frame18.case7
  · exact Green51Frame18.case8
  · exact Green51Frame18.case9
  · exact Green51Frame18.case10
  · exact Green51Frame18.case11
  · exact Green51Frame18.case12
  · exact Green51Frame18.case13

theorem at19 : Covers 19 (nextSets (models 6)) := by
  apply extend (by decide) at18
  intro i
  change Fin 25 at i
  fin_cases i
  · exact Green51Frame19.case0
  · exact Green51Frame19.case1
  · exact Green51Frame19.case2
  · exact Green51Frame19.case3
  · exact Green51Frame19.case4
  · exact Green51Frame19.case5
  · exact Green51Frame19.case6
  · exact Green51Frame19.case7
  · exact Green51Frame19.case8
  · exact Green51Frame19.case9
  · exact Green51Frame19.case10
  · exact Green51Frame19.case11
  · exact Green51Frame19.case12
  · exact Green51Frame19.case13
  · exact Green51Frame19.case14
  · exact Green51Frame19.case15
  · exact Green51Frame19.case16
  · exact Green51Frame19.case17
  · exact Green51Frame19.case18
  · exact Green51Frame19.case19
  · exact Green51Frame19.case20
  · exact Green51Frame19.case21
  · exact Green51Frame19.case22
  · exact Green51Frame19.case23
  · exact Green51Frame19.case24

theorem at20 : Covers 20 (nextSets (models 7)) := by
  apply extend (by decide) at19
  intro i
  change Fin 23 at i
  fin_cases i
  · exact Green51Frame20.case0
  · exact Green51Frame20.case1
  · exact Green51Frame20.case2
  · exact Green51Frame20.case3
  · exact Green51Frame20.case4
  · exact Green51Frame20.case5
  · exact Green51Frame20.case6
  · exact Green51Frame20.case7
  · exact Green51Frame20.case8
  · exact Green51Frame20.case9
  · exact Green51Frame20.case10
  · exact Green51Frame20.case11
  · exact Green51Frame20.case12
  · exact Green51Frame20.case13
  · exact Green51Frame20.case14
  · exact Green51Frame20.case15
  · exact Green51Frame20.case16
  · exact Green51Frame20.case17
  · exact Green51Frame20.case18
  · exact Green51Frame20.case19
  · exact Green51Frame20.case20
  · exact Green51Frame20.case21
  · exact Green51Frame20.case22

end Green51FrameExhaustion
#print axioms Green51FrameExhaustion.at14
#print axioms Green51FrameExhaustion.at15
#print axioms Green51FrameExhaustion.at16
#print axioms Green51FrameExhaustion.at17
#print axioms Green51FrameExhaustion.at18
#print axioms Green51FrameExhaustion.at19
#print axioms Green51FrameExhaustion.at20
