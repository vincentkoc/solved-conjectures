import Green51FrameCatalogue

/-! # One-point extensions to 19 sites, cases 25 through 25 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame19
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens24 : List ℕ := [0x65920d8b8071a049,0xe2856753c6d4c510]
private def roots24 : List Extension := [⟨884,22,0x229211748e862ccd⟩,
  ⟨1452,21,0x113b64c4c1060ac8e⟩]
private def tape24 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 24 [])),gens24,((roots24).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case24 : Advances ((models 5).getD 24 []) (models 6) := by
  apply row gens24 roots24 tape24
  all_goals decide +kernel

end Green51Frame19
#print axioms Green51Frame19.case24
