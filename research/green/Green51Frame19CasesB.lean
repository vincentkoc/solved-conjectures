import Green51FrameCatalogue

/-! # One-point extensions to 19 sites, cases 7 through 12 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame19
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens6 : List ℕ := [0xb62928398a418820,0x115a928398a418820,0xc5a9f0198a72212d,0xc5a5d0298671214d]
private def roots6 : List Extension := [⟨1259,11,0xc888888352f538c1⟩]
private def tape6 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 6 [])),gens6,((roots6).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case6 : Advances ((models 5).getD 6 []) (models 6) := by
  apply row gens6 roots6 tape6
  all_goals decide +kernel

private def gens7 : List ℕ := [0xc5a927418a418820,0xc5a9c8398a418820,0xc5bd28398a418820,0xc82928398a418820,0x115a928398a418820,0xc49d5058462334a4,0xc49d6f50462215a6,0xc524f0584cd29062]
private def roots7 : List Extension := [⟨875,2,0xc5b8ea784a433443⟩,
  ⟨1866,3,0xc6bc0e4aca43a043⟩,
  ⟨2395,6,0xf62c23021c92b4c4⟩,
  ⟨3905,12,0xc5a928398a418820⟩,
  ⟨3906,13,0xc5a928398a418820⟩]
private def tape7 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 7 [])),gens7,((roots7).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case7 : Advances ((models 5).getD 7 []) (models 6) := by
  apply row gens7 roots7 tape7
  all_goals decide +kernel

private def gens8 : List ℕ := [0xc5bd28398a418820,0xc82928398a418820,0x115a928398a418820,0xc52ca66844341dc9,0xc5a8221a507214cd,0xc5a822191a64b8e8]
private def roots8 : List Extension := [⟨1643,4,0xc53a27405a610c85⟩,
  ⟨3610,13,0x11185505a1c9698a4⟩]
private def tape8 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 8 [])),gens8,((roots8).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case8 : Advances ((models 5).getD 8 []) (models 6) := by
  apply row gens8 roots8 tape8
  all_goals decide +kernel

private def gens9 : List ℕ := [0x115a928398a418820,0xc28c266a5ea82d07,0xc28c266a9c941e0b,0xc4146b801ea725a6]
private def roots9 : List Extension := [⟨2283,12,0x12304a21a20b4b94f⟩]
private def tape9 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 9 [])),gens9,((roots9).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case9 : Advances ((models 5).getD 9 []) (models 6) := by
  apply row gens9 roots9 tape9
  all_goals decide +kernel

private def gens10 : List ℕ := [0xc5bd28398a418820,0xc82928398a418820,0x115a928398a418820,0xc52d0970823694c4,0xb530a66882372127,0xc5a8ee4b48508062]
private def roots10 : List Extension := [⟨875,6,0xc5bce90b90253605⟩,
  ⟨1615,8,0xc4be27418241b405⟩,
  ⟨1622,10,0xc32a254b44e81de4⟩,
  ⟨3591,14,0xc5a928398a418820⟩,
  ⟨3595,15,0xc5a928398a418820⟩]
private def tape10 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 10 [])),gens10,((roots10).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case10 : Advances ((models 5).getD 10 []) (models 6) := by
  apply row gens10 roots10 tape10
  all_goals decide +kernel

private def gens11 : List ℕ := [0xc5bd28398a418820,0xc82928398a418820,0x115a928398a418820,0xb628a66a12e18801,0xc5a9c7414cd00443,0xc5a928391a608062]
private def roots11 : List Extension := [⟨882,7,0xc5a0a3541a7239e2⟩,
  ⟨1372,2,0xb430a3239ea019a1⟩,
  ⟨1615,8,0xc70625028c23a06d⟩,
  ⟨3591,16,0xc5a928398a418820⟩,
  ⟨3595,17,0xc5a928398a418820⟩,
  ⟨3610,15,0xc49d50591a3118a1⟩,
  ⟨3662,18,0xc5a928398a418820⟩]
private def tape11 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 11 [])),gens11,((roots11).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case11 : Advances ((models 5).getD 11 []) (models 6) := by
  apply row gens11 roots11 tape11
  all_goals decide +kernel

end Green51Frame19
#print axioms Green51Frame19.case6
#print axioms Green51Frame19.case7
#print axioms Green51Frame19.case8
#print axioms Green51Frame19.case9
#print axioms Green51Frame19.case10
#print axioms Green51Frame19.case11
