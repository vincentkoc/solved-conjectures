import Green51FrameCatalogue

/-! # One-point extensions to 15 sites, cases 1 through 4 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame15
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens0 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a410c20,0xc5a928398a320820,0xc5a9283988518820,0xc5a928394c418820,0xc5a9283b4a418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a548398a418820,0xc52d28398a418820,0xb62928398a418820]
private def roots0 : List Extension := [⟨455,0,0xc5a928398a418820⟩,
  ⟨963,1,0xc5a928398a418820⟩,
  ⟨1985,2,0xc5a928398a418820⟩,
  ⟨1991,3,0xc5a928398a418820⟩,
  ⟨4032,4,0xc5a928398a418820⟩,
  ⟨4035,5,0xc5a928398a418820⟩]
private def tape0 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 1).getD 0 [])),gens0,((roots0).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case0 : Advances ((models 1).getD 0 []) (models 2) := by
  apply row gens0 roots0 tape0
  all_goals decide +kernel

private def gens1 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a410c20,0xc5a928398a320820,0xc5a9283988518820,0xc5a928394c418820,0xc5a92831ca418820,0xc5a927418a418820,0xc5a92d398a418820,0xc5a548398a418820,0xc52d28398a418820,0xb62928398a418820]
private def roots1 : List Extension := [⟨783,1,0xc584062906e52507⟩,
  ⟨1799,3,0xc1040b52507698a4⟩,
  ⟨3843,5,0x62906c5a92838820⟩,
  ⟨3855,6,0xc5a928398a418820⟩]
private def tape1 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 1).getD 1 [])),gens1,((roots1).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case1 : Advances ((models 1).getD 1 []) (models 2) := by
  apply row gens1 roots1 tape1
  all_goals decide +kernel

private def gens2 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a410c20,0xc5a928398a320820,0xc5a9283988518820,0xc5a928394c418820,0xc5a92831ca418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a548398a418820,0xc5b528398a418820,0xb62928398a418820]
private def roots2 : List Extension := [⟨1055,2,0xc018a4189cb52507⟩,
  ⟨3087,5,0x10316a4a0ed31483⟩]
private def tape2 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 1).getD 2 [])),gens2,((roots2).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case2 : Advances ((models 1).getD 2 []) (models 2) := by
  apply row gens2 roots2 tape2
  all_goals decide +kernel

private def gens3 : List ℕ := [0xc5a928398a418801,0xc5a928398a418440,0xc5a928398a410c20,0xc5a928398a320820,0xc5a9283988518820,0xc5a928394c418820,0xc5a92831ca418820,0xc5a927418a418820,0xc5a909398a418820,0xc5a548398a418820,0xc52d28398a418820,0xb62928398a418820]
private def roots3 : List Extension := [⟨63,4,0x6290620b98b52507⟩]
private def tape3 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 1).getD 3 [])),gens3,((roots3).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case3 : Advances ((models 1).getD 3 []) (models 2) := by
  apply row gens3 roots3 tape3
  all_goals decide +kernel

end Green51Frame15
#print axioms Green51Frame15.case0
#print axioms Green51Frame15.case1
#print axioms Green51Frame15.case2
#print axioms Green51Frame15.case3
