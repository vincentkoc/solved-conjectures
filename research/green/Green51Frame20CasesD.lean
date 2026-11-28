import Green51FrameRowEvidence

/-! # One-point extensions to 20 sites, cases 19 through 23 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame20
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens18 : List ℕ := [0x1183cee491a610c01,0x108bc8d31dc910c20]
private def roots18 : List Extension := [⟨882,14,0xc896041b52f305ca⟩,
  ⟨1724,6,0x111a64831c227360f⟩,
  ⟨3879,19,0xc91464781ab3a271⟩,
  ⟨3900,21,0x13530c520c22438e9⟩]
private def tape18 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 18 [])),gens18,((roots18).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence18 : Evidence ((models 6).getD 18 []) (models 7) := by
  refine ⟨gens18,roots18,tape18,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case18 : Advances ((models 6).getD 18 []) (models 7) := evidence18.advances

private def gens19 : List ℕ := [0xc52d28394c418440]
private def roots19 : List Extension := [⟨4062,18,0x138814681d92588af⟩,
  ⟨4063,21,0x13920836bd70308a1⟩]
private def tape19 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 19 [])),gens19,((roots19).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence19 : Evidence ((models 6).getD 19 []) (models 7) := by
  refine ⟨gens19,roots19,tape19,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case19 : Advances ((models 6).getD 19 []) (models 7) := evidence19.advances

private def gens20 : List ℕ := [0xf8ac62025c8219a5,0x117c12870823694c4]
private def roots20 : List Extension := [⟨3816,19,0x139396f5184503483⟩]
private def tape20 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 20 [])),gens20,((roots20).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence20 : Evidence ((models 6).getD 20 []) (models 7) := by
  refine ⟨gens20,roots20,tape20,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case20 : Advances ((models 6).getD 20 []) (models 7) := evidence20.advances

private def gens21 : List ℕ := [0x64916f0b0aa6c4e0,0x4199b23aa0c5c420]
private def roots21 : List Extension := [⟨3999,21,0x304662741883c8c1⟩]
private def tape21 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 21 [])),gens21,((roots21).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence21 : Evidence ((models 6).getD 21 []) (models 7) := by
  refine ⟨gens21,roots21,tape21,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case21 : Advances ((models 6).getD 21 []) (models 7) := evidence21.advances

private def gens22 : List ℕ := [0x27a64d3a16123870]
private def roots22 : List Extension := [⟨3916,20,0xf8c2670b16d34865⟩,
  ⟨3940,21,0xb6c0b17264601068⟩]
private def tape22 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 22 [])),gens22,((roots22).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence22 : Evidence ((models 6).getD 22 []) (models 7) := by
  refine ⟨gens22,roots22,tape22,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case22 : Advances ((models 6).getD 22 []) (models 7) := evidence22.advances

end Green51Frame20
#print axioms Green51Frame20.case18
#print axioms Green51Frame20.case19
#print axioms Green51Frame20.case20
#print axioms Green51Frame20.case21
#print axioms Green51Frame20.case22
