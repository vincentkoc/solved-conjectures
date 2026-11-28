import Green51FrameCatalogue

/-! # One-point extensions to 18 sites, cases 1 through 6 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame18
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens0 : List ℕ := [0xb62928398a418820,0xc5a9f0198a72212d,0xc5a5d029de653448]
private def roots0 : List Extension := [⟨948,0,0xc5a928398a418820⟩,
  ⟨1246,1,0xc5a928398a418820⟩,
  ⟨1259,2,0xc5a928398a418820⟩,
  ⟨3147,3,0xc5a928398a418820⟩,
  ⟨3149,4,0xc5a928398a418820⟩,
  ⟨3166,5,0xc5a928398a418820⟩,
  ⟨4020,6,0xc5a928398a418820⟩]
private def tape0 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 0 [])),gens0,((roots0).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case0 : Advances ((models 4).getD 0 []) (models 5) := by
  apply row gens0 roots0 tape0
  all_goals decide +kernel

private def gens1 : List ℕ := [0xc5a928398a418801,0xc5a928398a410c20,0xc5a9283988518820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a9c8398a418820,0xc5bd28398a418820,0xc2080d325ea82d07,0xc2080d329c941e0b,0xc39050581ea725a6]
private def roots1 : List Extension := [⟨874,1,0xc59468385c97a8cd⟩,
  ⟨2282,7,0xc5a928398a418820⟩,
  ⟨2410,8,0xc5a928398a418820⟩,
  ⟨3946,9,0xc5a928398a418820⟩]
private def tape1 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 1 [])),gens1,((roots1).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case1 : Advances ((models 4).getD 1 []) (models 5) := by
  apply row gens1 roots1 tape1
  all_goals decide +kernel

private def gens2 : List ℕ := [0xc5a927418a418820,0xc5a9c8398a418820,0xc5bd28398a418820,0xc82928398a418820,0xc49d50591a3118a1,0xc49d6f511a3094c2,0xc524f05888669461]
private def roots2 : List Extension := [⟨875,2,0xc588888352f53826⟩,
  ⟨2270,7,0xa624f0584cd29062⟩,
  ⟨2394,10,0xc5a928398a418820⟩,
  ⟨2395,11,0xc5a928398a418820⟩,
  ⟨2419,12,0xc5a928398a418820⟩,
  ⟨2890,13,0xc5a928398a418820⟩,
  ⟨3905,14,0xc5a928398a418820⟩,
  ⟨3907,15,0xc5a928398a418820⟩]
private def tape2 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 2 [])),gens2,((roots2).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case2 : Advances ((models 4).getD 2 []) (models 5) := by
  apply row gens2 roots2 tape2
  all_goals decide +kernel

private def gens3 : List ℕ := [0xc5bd28398a418820,0xc82928398a418820,0xc52cc56882372127,0xc5a8221a507214cd,0xc5a822191a64b8e8]
private def roots3 : List Extension := [⟨877,1,0xc595033b82933daa⟩,
  ⟨2270,8,0xb628a66844372507⟩,
  ⟨2283,11,0xa62d09718ad18402⟩,
  ⟨2291,12,0xb628ee4846269885⟩,
  ⟨2484,16,0xc5a928398a418820⟩,
  ⟨2638,13,0xb619231200153c85⟩,
  ⟨2667,17,0xc5a928398a418820⟩,
  ⟨2669,18,0xc5a928398a418820⟩,
  ⟨3591,19,0xc5a928398a418820⟩,
  ⟨3595,20,0xc5a928398a418820⟩,
  ⟨3610,21,0xc5a928398a418820⟩]
private def tape3 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 3 [])),gens3,((roots3).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case3 : Advances ((models 4).getD 3 []) (models 5) := by
  apply row gens3 roots3 tape3
  all_goals decide +kernel

private def gens4 : List ℕ := [0xc5a928398a418801,0xc5a9283b4a418820,0xc5a9c8398a418820,0xc5bd28398a418820,0xb62928398a418820,0x105a928398a418820,0xc5980742462215ea,0xc5a4c3100853a1ea]
private def roots4 : List Extension := [⟨874,3,0xc599237c1a871542⟩,
  ⟨876,4,0xc5a4242b4433a1ea⟩,
  ⟨1246,7,0xc0a92669ca418a0b⟩,
  ⟨1260,10,0xc42d4970ca2099a0⟩,
  ⟨1388,13,0xb3306910101229e5⟩,
  ⟨1830,14,0xc5984e484e853c85⟩,
  ⟨1834,21,0xc5a4ef5140110ccd⟩]
private def tape4 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 4 [])),gens4,((roots4).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case4 : Advances ((models 4).getD 4 []) (models 5) := by
  apply row gens4 roots4 tape4
  all_goals decide +kernel

private def gens5 : List ℕ := [0xc5a928398a410c20,0xc5a9283b4a418820,0xc5a9c8398a418820,0xc5bd28398a418820,0xb62928398a418820,0x105a928398a418820,0xc5a8400a50769885]
private def roots5 : List Extension := [⟨874,4,0xc5808e29da81bc4a⟩,
  ⟨1259,11,0xc42d4970ca23040d⟩,
  ⟨1387,13,0xb6b04e184e0510af⟩,
  ⟨1635,13,0xc48d66110e80954f⟩,
  ⟨1643,17,0xc79d6e408ad08cc4⟩,
  ⟨1834,20,0xc5a4ef5048533443⟩]
private def tape5 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 4).getD 5 [])),gens5,((roots5).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case5 : Advances ((models 4).getD 5 []) (models 5) := by
  apply row gens5 roots5 tape5
  all_goals decide +kernel

end Green51Frame18
#print axioms Green51Frame18.case0
#print axioms Green51Frame18.case1
#print axioms Green51Frame18.case2
#print axioms Green51Frame18.case3
#print axioms Green51Frame18.case4
#print axioms Green51Frame18.case5
