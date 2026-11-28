import Green51FrameCatalogue

/-! # One-point extensions to 18 sites, cases 7 through 12 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame18
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens6 : List ℕ := [0xc5a928398a418801,0xc5a928398a410c20,0xc5a9283988518820,0xc5a9283b4a418820,0xc5a9c8398a418820,0xc5bd28398a418820,0xb62928398a418820,0x105a928398a418820,0xc598083a462291ea,0xc59048381c97a9a6]
private def roots6 : List Extension := [⟨874,5,0xc59468385c97a8cd⟩,
  ⟨1258,12,0xc3ad4e4b42611464⟩,
  ⟨1386,18,0xb730ef414241984d⟩,
  ⟨1834,19,0xc5b4af5050772443⟩]
private def tape6 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 6 [])),gens6,((roots6).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case6 : Advances ((models 4).getD 6 []) (models 5) := by
  apply row gens6 roots6 tape6
  all_goals decide +kernel

private def gens7 : List ℕ := [0xc5a9c8398a418820,0xc5bd28398a418820,0xb62928398a418820,0x105a928398a418820,0xc5a5483848510ccd,0xc5a92838820698a4,0xc5a9283b48510c01]
private def roots7 : List Extension := [⟨875,4,0xc5bd5021d2070503⟩,
  ⟨877,5,0xc596043a8c90bdae⟩,
  ⟨1246,8,0xc2ad46685c941c43⟩,
  ⟨1268,12,0xc42d49734c128864⟩,
  ⟨1371,13,0xc72c4d19d4f09480⟩,
  ⟨1395,18,0xc7acee408612b4c4⟩,
  ⟨1803,14,0xc714905a0c268dea⟩,
  ⟨1805,15,0xc78c4b820c42b52e⟩,
  ⟨1835,21,0xc80c2f51507725a6⟩,
  ⟨1868,20,0xc810483a9a6005c9⟩]
private def tape7 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 7 [])),gens7,((roots7).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case7 : Advances ((models 4).getD 7 []) (models 5) := by
  apply row gens7 roots7 tape7
  all_goals decide +kernel

private def gens8 : List ℕ := [0xb62928398a418820,0x105a928398a418820,0xc58c2f524cd21507,0xc5942e488e853da6]
private def roots8 : List Extension := [⟨877,5,0xc5c0a41b4c14bd4e⟩,
  ⟨948,6,0xc5a12d538cf2c067⟩,
  ⟨1246,9,0xc4146b8054f4b8cd⟩,
  ⟨1259,14,0xc8390a7848569843⟩,
  ⟨1389,19,0xc828a6684434b8e8⟩]
private def tape8 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 8 [])),gens8,((roots8).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case8 : Advances ((models 4).getD 8 []) (models 5) := by
  apply row gens8 roots8 tape8
  all_goals decide +kernel

private def gens9 : List ℕ := [0xc5a928398a418801,0xc5a9283b4a418820,0xc5a9c8398a418820,0xc7a928398a418820,0x105a928398a418820,0xb628c42806241dc9]
private def roots9 : List Extension := [⟨748,11,0xc581431190d225c5⟩,
  ⟨1260,13,0xc6a562311002a9e1⟩,
  ⟨1388,14,0xc0ac8e2b5061bd42⟩,
  ⟨3174,21,0x881d8a59045305a3⟩,
  ⟨3180,20,0x979d8b51022299a3⟩,
  ⟨3370,22,0xc5a928398a418820⟩]
private def tape9 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 9 [])),gens9,((roots9).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case9 : Advances ((models 4).getD 9 []) (models 5) := by
  apply row gens9 roots9 tape9
  all_goals decide +kernel

private def gens10 : List ℕ := [0xc5a928398a418440,0xc5a9283b4a418820,0xc5a9c8398a418820,0xc7a928398a418820,0x105a928398a418820,0xc314203a50323d6a]
private def roots10 : List Extension := [⟨749,12,0xc585421b4e62b889⟩,
  ⟨877,13,0xc58cce695040bc0a⟩,
  ⟨1389,15,0xc0406f1190d224ae⟩,
  ⟨2285,17,0x963d6e4140d30c81⟩,
  ⟨2409,21,0x362962819242b50e⟩,
  ⟨2413,20,0xe62a09590060946d⟩,
  ⟨3365,22,0x1053d915b4a130082⟩,
  ⟨3429,23,0xc5a928398a418820⟩]
private def tape10 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 10 [])),gens10,((roots10).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case10 : Advances ((models 4).getD 10 []) (models 5) := by
  apply row gens10 roots10 tape10
  all_goals decide +kernel

private def gens11 : List ℕ := [0xc5a9c8398a418820,0xc7a928398a418820,0x105a928398a418820,0xc4a16a3848510ccd,0xb49d8a4088608cad,0xc5a92838820698a4]
private def roots11 : List Extension := [⟨756,16,0xc595466b92140867⟩,
  ⟨883,18,0xb6214e799a128c44⟩,
  ⟨1386,19,0xc2acca6b82912067⟩,
  ⟨1387,20,0xc42d2a7342611483⟩,
  ⟨3341,22,0x106450e4840269486⟩,
  ⟨3402,24,0xc5a928398a418820⟩]
private def tape11 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 11 [])),gens11,((roots11).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case11 : Advances ((models 4).getD 11 []) (models 5) := by
  apply row gens11 roots11 tape11
  all_goals decide +kernel

end Green51Frame18
#print axioms Green51Frame18.case6
#print axioms Green51Frame18.case7
#print axioms Green51Frame18.case8
#print axioms Green51Frame18.case9
#print axioms Green51Frame18.case10
#print axioms Green51Frame18.case11
