import Green51FrameCatalogue

/-! # One-point extensions to 17 sites, cases 1 through 6 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame17
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens0 : List ℕ := [0xc5a928398a418801,0xc5a928398a410c20,0xc5a9283988518820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a9c8398a418820,0xc5bd28398a418820,0xb62928398a418820,0xc5880f525a629107,0xc5900e489077a9a6]
private def roots0 : List Extension := [⟨874,0,0xc5a928398a418820⟩,
  ⟨1246,1,0xc5a928398a418820⟩,
  ⟨1258,2,0xc5a928398a418820⟩,
  ⟨1386,3,0xc5a928398a418820⟩,
  ⟨3147,4,0xc5a928398a418820⟩,
  ⟨3150,5,0xc5a928398a418820⟩,
  ⟨3166,6,0xc5a928398a418820⟩,
  ⟨3178,7,0xc5a928398a418820⟩,
  ⟨3946,8,0xc5a928398a418820⟩]
private def tape0 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 3).getD 0 [])),gens0,((roots0).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case0 : Advances ((models 3).getD 0 []) (models 4) := by
  apply row gens0 roots0 tape0
  all_goals decide +kernel

private def gens1 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a909398a418820,0xc5a9c8398a418820,0xc52d28398a418820,0xc7a928398a418820,0xc5a92838403234c5,0xc5a8c5204033b928,0xc3156a204071b928]
private def roots1 : List Extension := [⟨732,2,0xc5092431da51c161⟩,
  ⟨2265,4,0x962cc3100853a1ea⟩,
  ⟨2268,5,0xa62cc5208013b928⟩,
  ⟨2709,9,0xc5a928398a418820⟩,
  ⟨2716,10,0xc5a928398a418820⟩]
private def tape1 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 3).getD 1 [])),gens1,((roots1).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case1 : Advances ((models 3).getD 1 []) (models 4) := by
  apply row gens1 roots1 tape1
  all_goals decide +kernel

private def gens2 : List ℕ := [0xc5a928398a418801,0xc5a928398a410c20,0xc5a9283988518820,0xc5a9283b4a418820,0xc5a909398a418820,0xc5a9c8398a418820,0xc52d28398a418820,0xc7a928398a418820,0xc4a16a380a4189a6,0xc5a92838820698a4]
private def roots2 : List Extension := [⟨746,3,0xc595466b82912067⟩,
  ⟨2266,5,0x662d45209c901c28⟩,
  ⟨2270,6,0x462c48381c9699ea⟩,
  ⟨2282,7,0xa62d2838823218ad⟩,
  ⟨2699,9,0x661564500471a1c9⟩,
  ⟨2702,10,0x9621675040469865⟩,
  ⟨2730,11,0xc5a928398a418820⟩,
  ⟨2762,12,0xc5a928398a418820⟩,
  ⟨2766,13,0xc5a928398a418820⟩]
private def tape2 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 3).getD 2 [])),gens2,((roots2).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case2 : Advances ((models 3).getD 2 []) (models 4) := by
  apply row gens2 roots2 tape2
  all_goals decide +kernel

private def gens3 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a410c20,0xc5a9283988518820,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a9c8398a418820,0xc52d28398a418820,0xb62928398a418820,0xf5a928398a418820,0x629041025077b16a]
private def roots3 : List Extension := [⟨729,6,0xc59c45201a67a9c9⟩]
private def tape3 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 3).getD 3 [])),gens3,((roots3).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case3 : Advances ((models 3).getD 3 []) (models 4) := by
  apply row gens3 roots3 tape3
  all_goals decide +kernel

private def gens4 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a9c8398a418820,0xc52d28398a418820,0xb62928398a418820,0xf5a928398a418820,0x941d8b518a320820]
private def roots4 : List Extension := [⟨729,5,0xc5914d308e8005c9⟩,
  ⟨1745,13,0x67ac0e488e85120c⟩]
private def tape4 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 3).getD 4 [])),gens4,((roots4).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case4 : Advances ((models 3).getD 4 []) (models 4) := by
  apply row gens4 roots4 tape4
  all_goals decide +kernel

private def gens5 : List ℕ := [0xc5a928398a418801,0xc5a928398a410c20,0xc5a9283988518820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a9c8398a418820,0xc52d28398a418820,0xb62928398a418820,0xf5a928398a418820,0x941d8b500a4189a6,0xc5a92838820698a4]
private def roots5 : List Extension := [⟨730,4,0xc588ce481ea39105⟩,
  ⟨746,7,0xc59d2f5182d208a3⟩,
  ⟨1738,10,0xb7242d3314801464⟩]
private def tape5 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 3).getD 5 [])),gens5,((roots5).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case5 : Advances ((models 3).getD 5 []) (models 4) := by
  apply row gens5 roots5 tape5
  all_goals decide +kernel

end Green51Frame17
#print axioms Green51Frame17.case0
#print axioms Green51Frame17.case1
#print axioms Green51Frame17.case2
#print axioms Green51Frame17.case3
#print axioms Green51Frame17.case4
#print axioms Green51Frame17.case5
