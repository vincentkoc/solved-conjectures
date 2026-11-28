import Green51FrameCatalogue

/-! # One-point extensions to 16 sites, cases 1 through 6 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame16
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens0 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a410c20,0xc5a9283988518820,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a9c8398a418820,0xc52d28398a418820,0xb62928398a418820,0xc5a84102507698a4]
private def roots0 : List Extension := [⟨729,0,0xc5a928398a418820⟩,
  ⟨1611,1,0xc5a928398a418820⟩,
  ⟨1625,2,0xc5a928398a418820⟩,
  ⟨3591,3,0xc5a928398a418820⟩,
  ⟨3595,4,0xc5a928398a418820⟩,
  ⟨3609,5,0xc5a928398a418820⟩,
  ⟨3657,6,0xc5a928398a418820⟩,
  ⟨3801,7,0xc5a928398a418820⟩]
private def tape0 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 2).getD 0 [])),gens0,((roots0).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case0 : Advances ((models 2).getD 0 []) (models 3) := by
  apply row gens0 roots0 tape0
  all_goals decide +kernel

private def gens1 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a320820,0xc5a9283988518820,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a548398a418820,0xc5b928398a418820,0xb62928398a418820,0xc598a41a92838820]
private def roots1 : List Extension := [⟨1229,2,0xc02d431250521da6⟩,
  ⟨3143,4,0x10316a1a507234c5⟩,
  ⟨3149,6,0x94316a398a311020⟩,
  ⟨3276,8,0xc5a928398a418820⟩,
  ⟨3279,9,0xc5a928398a418820⟩]
private def tape1 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 2).getD 1 [])),gens1,((roots1).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case1 : Advances ((models 2).getD 1 []) (models 3) := by
  apply row gens1 roots1 tape1
  all_goals decide +kernel

private def gens2 : List ℕ := [0xc5a928398a418801,0xc5a928398a410c20,0xc5a928398a320820,0xc5a9283988518820,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a548398a418820,0xc52d28398a418820,0xc72928398a418820,0xc3148312d4941c20]
private def roots2 : List Extension := [⟨462,1,0xc5a9a62840e4a067⟩,
  ⟨2247,5,0x62d4312507291a6⟩,
  ⟨2254,6,0x262d41018ae4a087⟩,
  ⟨2510,9,0x7525ec5840d31483⟩]
private def tape2 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 2).getD 2 [])),gens2,((roots2).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case2 : Advances ((models 2).getD 2 []) (models 3) := by
  apply row gens2 roots2 tape2
  all_goals decide +kernel

private def gens3 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a410c20,0xc5a9283988518820,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a548398a418820,0xc52d28398a418820,0xc72928398a418820,0xc5a92838820698a4]
private def roots3 : List Extension := [⟨473,2,0xc4a1eb501a629062⟩,
  ⟨2251,6,0x62d43118a723928⟩,
  ⟨2265,7,0x462d4d301c918907⟩,
  ⟨2505,8,0x7525ec598a010483⟩]
private def tape3 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 2).getD 3 [])),gens3,((roots3).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case3 : Advances ((models 2).getD 3 []) (models 3) := by
  apply row gens3 roots3 tape3
  all_goals decide +kernel

private def gens4 : List ℕ := [0xc5a928398a418440,0xc5a928398a410c20,0xc5a928398a320820,0xc5a9283988518820,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a548398a418820,0xc52d28398a418820,0xb62928398a418820,0xe5a928398a418820]
private def roots4 : List Extension := [⟨455,4,0xc5a84102507698a4⟩]
private def tape4 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 2).getD 4 [])),gens4,((roots4).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case4 : Advances ((models 2).getD 4 []) (models 3) := by
  apply row gens4 roots4 tape4
  all_goals decide +kernel

private def gens5 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a320820,0xc5a9283988518820,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a548398a418820,0xc52d28398a418820,0xb62928398a418820,0xe5a928398a418820]
private def roots5 : List Extension := [⟨461,6,0xc5a9c9418a101062⟩]
private def tape5 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 2).getD 5 [])),gens5,((roots5).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case5 : Advances ((models 2).getD 5 []) (models 3) := by
  apply row gens5 roots5 tape5
  all_goals decide +kernel

end Green51Frame16
#print axioms Green51Frame16.case0
#print axioms Green51Frame16.case1
#print axioms Green51Frame16.case2
#print axioms Green51Frame16.case3
#print axioms Green51Frame16.case4
#print axioms Green51Frame16.case5
