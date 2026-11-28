import Green51FrameCatalogue

/-! # One-point extensions to 14 sites, cases 1 through 1 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame14
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens0 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a410c20,0xc5a928398a320820,0xc5a9283988518820,0xc5a928394c418820,0xc5a92831ca418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a548398a418820,0xc52d28398a418820,0xb62928398a418820]
private def roots0 : List Extension := [⟨63,0,0xc5a928398a418820⟩,
  ⟨255,1,0xc5a928398a418820⟩,
  ⟨1023,2,0xc5a928398a418820⟩,
  ⟨4095,3,0xc5a928398a418820⟩]
private def tape0 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 0).getD 0 [])),gens0,((roots0).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case0 : Advances ((models 0).getD 0 []) (models 1) := by
  apply row gens0 roots0 tape0
  all_goals decide +kernel

end Green51Frame14
#print axioms Green51Frame14.case0
