import Green51FrameRowEvidence

/-! # One-point extensions to 20 sites, cases 1 through 6 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame20
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens0 : List ℕ := [0xc92928398a418820,0xc5948f444c268d30,0xc5b4c7838a320949]
private def roots0 : List Extension := [⟨1393,0,0xc5a928398a418820⟩,
  ⟨2284,1,0xc5a928398a418820⟩,
  ⟨2417,2,0xc5a928398a418820⟩,
  ⟨3149,3,0xc5a928398a418820⟩]
private def tape0 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 0 [])),gens0,((roots0).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence0 : Evidence ((models 6).getD 0 []) (models 7) := by
  refine ⟨gens0,roots0,tape0,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case0 : Advances ((models 6).getD 0 []) (models 7) := evidence0.advances

private def gens1 : List ℕ := [0xb62928398a418820,0x125a928398a418820,0xc588e5801e66a829,0xc590e3801c66a42a]
private def roots1 : List Extension := [⟨1260,3,0xc910b13b5e953826⟩]
private def tape1 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 1 [])),gens1,((roots1).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence1 : Evidence ((models 6).getD 1 []) (models 7) := by
  refine ⟨gens1,roots1,tape1,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case1 : Advances ((models 6).getD 1 []) (models 7) := evidence1.advances

private def gens2 : List ℕ := [0xc8a928398a418820,0x125a928398a418820,0xc5a1497146233420,0xc59dca784cd29062]
private def roots2 : List Extension := [⟨2417,4,0xc5a928398a418820⟩,
  ⟨3149,5,0xc5a928398a418820⟩,
  ⟨3907,6,0xc5a928398a418820⟩]
private def tape2 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 2 [])),gens2,((roots2).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence2 : Evidence ((models 6).getD 2 []) (models 7) := by
  refine ⟨gens2,roots2,tape2,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case2 : Advances ((models 6).getD 2 []) (models 7) := evidence2.advances

private def gens3 : List ℕ := [0x125a928398a418820,0xc581e21b4e8291c9,0xc581e21b88541da6]
private def roots3 : List Extension := [⟨2284,5,0x128bdc838c2069885⟩]
private def tape3 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 3 [])),gens3,((roots3).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence3 : Evidence ((models 6).getD 3 []) (models 7) := by
  refine ⟨gens3,roots3,tape3,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case3 : Advances ((models 6).getD 3 []) (models 7) := evidence3.advances

private def gens4 : List ℕ := [0x125a928398a418820,0xc8a9c740c01698a4]
private def roots4 : List Extension := [⟨2855,6,0x128882a794e8725a6⟩]
private def tape4 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 4 [])),gens4,((roots4).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence4 : Evidence ((models 6).getD 4 []) (models 7) := by
  refine ⟨gens4,roots4,tape4,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case4 : Advances ((models 6).getD 4 []) (models 7) := evidence4.advances

private def gens5 : List ℕ := [0xc49a0289d6a6c9e5,0xc2995122c2f72612,0xc718520c527810ab]
private def roots5 : List Extension := [⟨948,0,0xc9bced820d11a4aa⟩,
  ⟨2270,4,0xb93ce970462334a4⟩,
  ⟨2290,7,0xc5a928398a418820⟩,
  ⟨3591,8,0xc5a928398a418820⟩,
  ⟨3598,9,0xc5a928398a418820⟩,
  ⟨3630,10,0xc5a928398a418820⟩]
private def tape5 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 5 [])),gens5,((roots5).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence5 : Evidence ((models 6).getD 5 []) (models 7) := by
  refine ⟨gens5,roots5,tape5,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case5 : Advances ((models 6).getD 5 []) (models 7) := evidence5.advances

end Green51Frame20
#print axioms Green51Frame20.case0
#print axioms Green51Frame20.case1
#print axioms Green51Frame20.case2
#print axioms Green51Frame20.case3
#print axioms Green51Frame20.case4
#print axioms Green51Frame20.case5
