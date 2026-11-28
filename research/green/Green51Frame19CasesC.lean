import Green51FrameCatalogue

/-! # One-point extensions to 19 sites, cases 13 through 18 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame19
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens12 : List ℕ := [0xc5bd28398a418820,0xc82928398a418820,0x115a928398a418820,0xc5a8ee48443698a4,0xc5a928391a608062]
private def roots12 : List Extension := [⟨1615,9,0xc69970390af5086e⟩,
  ⟨3595,16,0xc7216f5006d28446⟩,
  ⟨3610,14,0xc49d50591a3118a1⟩,
  ⟨3651,19,0xc5a928398a418820⟩]
private def tape12 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 12 [])),gens12,((roots12).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case12 : Advances ((models 5).getD 12 []) (models 6) := by
  apply row gens12 roots12 tape12
  all_goals decide +kernel

private def gens13 : List ℕ := [0xc82928398a418820,0x115a928398a418820,0xc5a1497180129043,0xc5a12a7980118885]
private def roots13 : List Extension := [⟨939,2,0xb604a670de0411a9⟩,
  ⟨1371,8,0xc344272a46d79008⟩,
  ⟨1398,9,0xc444a3504f07904e⟩,
  ⟨2270,3,0x16194972ce810ca4⟩,
  ⟨3149,15,0x102b1e668121408e3⟩,
  ⟨3151,17,0x102b1e6681c138d02⟩,
  ⟨3166,19,0x113c1ee48ca2305a0⟩,
  ⟨3190,18,0xb6bd842a06e09c49⟩]
private def tape13 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 13 [])),gens13,((roots13).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case13 : Advances ((models 5).getD 13 []) (models 6) := by
  apply row gens13 roots13 tape13
  all_goals decide +kernel

private def gens14 : List ℕ := [0x115a928398a418820,0xc5bce970820214cd,0xc5b8ea7902010ccd]
private def roots14 : List Extension := [⟨885,11,0xc5a5483408e13ced⟩,
  ⟨940,9,0xc8c0a3234c14bdca⟩,
  ⟨1371,8,0xc44465139ea0b4c0⟩,
  ⟨2270,12,0x7641ee485a629043⟩,
  ⟨2285,13,0xb5450e48823694c4⟩,
  ⟨2395,15,0x1249d50591a3118a1⟩,
  ⟨2421,16,0x117c10970823694c4⟩]
private def tape14 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 14 [])),gens14,((roots14).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case14 : Advances ((models 5).getD 14 []) (models 6) := by
  apply row gens14 roots14 tape14
  all_goals decide +kernel

private def gens15 : List ℕ := [0x115a928398a418820,0xc7c0ee48440218ad,0xc5a909711a610c01,0xc52d09711a508c02,0xc49d5058c0428446]
private def roots15 : List Extension := [⟨882,9,0xc895c153d2d41203⟩,
  ⟨2270,13,0x98a1eb80462334a4⟩,
  ⟨2461,14,0x115bce9714cd18820⟩,
  ⟨2646,17,0x127410a7902568cc2⟩]
private def tape15 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 15 [])),gens15,((roots15).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case15 : Advances ((models 5).getD 15 []) (models 6) := by
  apply row gens15 roots15 tape15
  all_goals decide +kernel

private def gens16 : List ℕ := [0xc5bd28398a418820,0xc82928398a418820,0x115a928398a418820,0xc52cc56882372127]
private def roots16 : List Extension := [⟨3610,20,0xc5a928398a418820⟩]
private def tape16 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 16 [])),gens16,((roots16).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case16 : Advances ((models 5).getD 16 []) (models 6) := by
  apply row gens16 roots16 tape16
  all_goals decide +kernel

private def gens17 : List ℕ := [0xc82928398a418820,0x115a928398a418820,0xc5bdc740443291a6,0xb625483b44321420]
private def roots17 : List Extension := [⟨1246,4,0xc745474346208085⟩,
  ⟨3149,17,0x5041cc09de3321a2⟩,
  ⟨3166,19,0xd224f20094b7c0a6⟩,
  ⟨3173,18,0x602cf108dee2a482⟩,
  ⟨3276,21,0xc5a928398a418820⟩,
  ⟨3294,22,0xc5a928398a418820⟩,
  ⟨3300,21,0x36922959dd280181⟩]
private def tape17 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 17 [])),gens17,((roots17).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case17 : Advances ((models 5).getD 17 []) (models 6) := by
  apply row gens17 roots17 tape17
  all_goals decide +kernel

end Green51Frame19
#print axioms Green51Frame19.case12
#print axioms Green51Frame19.case13
#print axioms Green51Frame19.case14
#print axioms Green51Frame19.case15
#print axioms Green51Frame19.case16
#print axioms Green51Frame19.case17
