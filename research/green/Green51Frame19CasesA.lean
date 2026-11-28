import Green51FrameCatalogue

/-! # One-point extensions to 19 sites, cases 1 through 6 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame19
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens0 : List ℕ := [0xb62928398a418820,0xc5b4c51be078a12a,0xc5b4c51b8f044549,0xc5c14933dcd41471]
private def roots0 : List Extension := [⟨1259,0,0xc5a928398a418820⟩,
  ⟨3147,1,0xc5a928398a418820⟩]
private def tape0 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 0 [])),gens0,((roots0).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case0 : Advances ((models 5).getD 0 []) (models 6) := by
  apply row gens0 roots0 tape0
  all_goals decide +kernel

private def gens1 : List ℕ := [0xc8a928398a418820,0xc58c2f524cd21507,0xc5942e4a8cd10d07]
private def roots1 : List Extension := [⟨2283,2,0xc5a928398a418820⟩,
  ⟨3147,3,0xc5a928398a418820⟩,
  ⟨3179,4,0xc5a928398a418820⟩]
private def tape1 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 1 [])),gens1,((roots1).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case1 : Advances ((models 5).getD 1 []) (models 6) := by
  apply row gens1 roots1 tape1
  all_goals decide +kernel

private def gens2 : List ℕ := [0xc8a928398a418820,0xc590b0429a03052f,0xc5bd0e124e1515b0]
private def roots2 : List Extension := [⟨948,0,0xc599d02262511ded⟩,
  ⟨1393,5,0xc5a928398a418820⟩,
  ⟨2270,2,0xb63d0e48c20290cd⟩,
  ⟨2284,6,0xc5a928398a418820⟩,
  ⟨2417,7,0xc5a928398a418820⟩,
  ⟨3149,8,0xc5a928398a418820⟩,
  ⟨3166,9,0xc5a928398a418820⟩,
  ⟨3174,10,0xc5a928398a418820⟩,
  ⟨3935,11,0xc5a928398a418820⟩]
private def tape2 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 2 [])),gens2,((roots2).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case2 : Advances ((models 5).getD 2 []) (models 6) := by
  apply row gens2 roots2 tape2
  all_goals decide +kernel

private def gens3 : List ℕ := [0xb62928398a418820,0x115a928398a418820,0xc598e140d22228af,0xc5bc40315a13c149,0xc598e1415441246e]
private def roots3 : List Extension := [⟨948,1,0xc599237c1a871542⟩,
  ⟨1246,3,0xc59945204e810d2e⟩,
  ⟨1260,10,0xc89d2f3394d81448⟩,
  ⟨2047,11,0xc5a4c3234458214e⟩]
private def tape3 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 3 [])),gens3,((roots3).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case3 : Advances ((models 5).getD 3 []) (models 6) := by
  apply row gens3 roots3 tape3
  all_goals decide +kernel

private def gens4 : List ℕ := [0xb62928398a418820,0x115a928398a418820,0xc5bc2313907290cd,0xc5a4242b44341dea]
private def roots4 : List Extension := [⟨948,1,0xc59e064386a2a44f⟩,
  ⟨1246,3,0xc8a405234433a14f⟩,
  ⟨1259,8,0xc8a5e740ccd080a4⟩,
  ⟨1844,4,0xc8a9f04348328826⟩,
  ⟨1849,9,0xc885a883c642894e⟩]
private def tape4 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 4 [])),gens4,((roots4).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case4 : Advances ((models 5).getD 4 []) (models 6) := by
  apply row gens4 roots4 tape4
  all_goals decide +kernel

private def gens5 : List ℕ := [0xb62928398a418820,0x115a928398a418820,0xc59490399497b82d,0xc5b4283a443215ea]
private def roots5 : List Extension := [⟨1259,9,0xc5bdc838462290cd⟩]
private def tape5 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 5 [])),gens5,((roots5).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case5 : Advances ((models 5).getD 5 []) (models 6) := by
  apply row gens5 roots5 tape5
  all_goals decide +kernel

end Green51Frame19
#print axioms Green51Frame19.case0
#print axioms Green51Frame19.case1
#print axioms Green51Frame19.case2
#print axioms Green51Frame19.case3
#print axioms Green51Frame19.case4
#print axioms Green51Frame19.case5
