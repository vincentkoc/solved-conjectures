import Green51FrameCatalogue

/-! # One-point extensions to 17 sites, cases 7 through 10 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame17
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens6 : List ℕ := [0xc5a928398a418801,0xc5a928398a410c20,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a909398a418820,0xc5a9c8398a418820,0xc52d28398a418820,0xb62928398a418820,0xf5a928398a418820]
private def roots6 : List Extension := [⟨730,7,0xc585421a485418ed⟩,
  ⟨734,5,0xc5a0c0088a47a9c9⟩,
  ⟨1683,10,0xc7acc4284603a1c9⟩,
  ⟨1686,9,0xb724c2200a38310a⟩,
  ⟨1690,12,0xc7ad274188518041⟩]
private def tape6 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 3).getD 6 [])),gens6,((roots6).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case6 : Advances ((models 3).getD 6 []) (models 4) := by
  apply row gens6 roots6 tape6
  all_goals decide +kernel

private def gens7 : List ℕ := [0xc5a928398a418801,0xc5a928398a410c20,0xc5a9283988518820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a9c8398a418820,0xc52d28398a418820,0xb62928398a418820,0xf5a928398a418820,0xc5a80312507291a6,0xc5a88d3082041dc9]
private def roots7 : List Extension := [⟨734,6,0xc5a045201a6725ea⟩,
  ⟨746,7,0xc5a12f5342620ca2⟩,
  ⟨874,8,0xc595033b8297994d⟩,
  ⟨1614,9,0xb830c42806272507⟩,
  ⟨1642,11,0xb8312740c41234c5⟩]
private def tape7 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 3).getD 7 [])),gens7,((roots7).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case7 : Advances ((models 3).getD 7 []) (models 4) := by
  apply row gens7 roots7 tape7
  all_goals decide +kernel

private def gens8 : List ℕ := [0xc5a928398a418440,0xc5a928398a320820,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a548398a418820,0xc5b928398a418820,0xb62928398a418820,0xf5a928398a418820,0xc598a41a92838820,0xa498a20b16839060]
private def roots8 : List Extension := [⟨1365,11,0xc0ac4a1a48829ccd⟩,
  ⟨1367,12,0x9030a8099433bd62⟩,
  ⟨1503,13,0xb42550608ad30404⟩]
private def tape8 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 3).getD 8 [])),gens8,((roots8).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case8 : Advances ((models 3).getD 8 []) (models 4) := by
  apply row gens8 roots8 tape8
  all_goals decide +kernel

private def gens9 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a320820,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a548398a418820,0xc5b928398a418820,0xb62928398a418820,0xf5a928398a418820,0x62b164184083b949]
private def roots9 : List Extension := [⟨1365,12,0x923028298e3509eb⟩,
  ⟨1372,10,0xb024a720550634c8⟩]
private def tape9 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 3).getD 9 [])),gens9,((roots9).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case9 : Advances ((models 3).getD 9 []) (models 4) := by
  apply row gens9 roots9 tape9
  all_goals decide +kernel

end Green51Frame17
#print axioms Green51Frame17.case6
#print axioms Green51Frame17.case7
#print axioms Green51Frame17.case8
#print axioms Green51Frame17.case9
