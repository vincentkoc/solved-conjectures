import Green51FrameCatalogue

/-! # One-point extensions to 18 sites, cases 13 through 14 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame18
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens12 : List ℕ := [0xc5a9283b4a418820,0xc5a9c8398a418820,0xc7a928398a418820,0x105a928398a418820,0xb628c52250718440,0x9620c312d4728480]
private def roots12 : List Extension := [⟨875,17,0xc5844f195c43b4c8⟩,
  ⟨876,18,0xc5844a195c469d06⟩,
  ⟨1386,20,0xc0ac4a19125418ed⟩,
  ⟨1388,20,0xc241aa3204770409⟩,
  ⟨3363,23,0x9430ef51041194cd⟩,
  ⟨3365,22,0xd34503088e98154c⟩,
  ⟨3370,24,0xe094eb53c6d4c510⟩]
private def tape12 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 12 [])),gens12,((roots12).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case12 : Advances ((models 4).getD 12 []) (models 5) := by
  apply row gens12 roots12 tape12
  all_goals decide +kernel

private def gens13 : List ℕ := [0xc5a928398a418801,0xc5a928398a410c20,0xc5a9283b4a418820,0xc5a9c8398a418820,0xc7a928398a418820,0x105a928398a418820,0x90158820947699eb,0x12925399047ae0c]
private def roots13 : List Extension := [⟨874,17,0xc594ca685c038d02⟩,
  ⟨1386,20,0xc2c0cf6a06703829⟩,
  ⟨3370,24,0x5231af12cca4c510⟩]
private def tape13 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 13 [])),gens13,((roots13).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case13 : Advances ((models 4).getD 13 []) (models 5) := by
  apply row gens13 roots13 tape13
  all_goals decide +kernel

end Green51Frame18
#print axioms Green51Frame18.case12
#print axioms Green51Frame18.case13
