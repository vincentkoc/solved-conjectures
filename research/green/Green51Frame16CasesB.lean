import Green51FrameCatalogue

/-! # One-point extensions to 16 sites, cases 7 through 7 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame16
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens6 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a410c20,0xc5a928398a320820,0xc5a928394c418820,0xc5a92831ca418820,0xc5a927418a418820,0xc5a92d398a418820,0xc5a548398a418820,0xc52d28398a418820,0xb62928398a418820,0xe5a928398a418820]
private def roots6 : List Extension := [⟨819,8,0xa490662a0e20bd8b⟩]
private def tape6 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 2).getD 6 [])),gens6,((roots6).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case6 : Advances ((models 2).getD 6 []) (models 3) := by
  apply row gens6 roots6 tape6
  all_goals decide +kernel

end Green51Frame16
#print axioms Green51Frame16.case6
