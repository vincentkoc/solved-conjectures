import Green51FrameCatalogue

/-! # One-point extensions to 19 sites, cases 19 through 24 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame19
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens18 : List ℕ := [0xc82928398a418820,0x115a928398a418820,0xb639e7404a4188cd,0xc5a928391a608062,0xc5a92838820698a4]
private def roots18 : List Extension := [⟨3163,19,0xd492470284b79606⟩,
  ⟨3276,22,0xc7ac0309dc8694c4⟩]
private def tape18 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 18 [])),gens18,((roots18).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case18 : Advances ((models 5).getD 18 []) (models 6) := by
  apply row gens18 roots18 tape18
  all_goals decide +kernel

private def gens19 : List ℕ := [0x115a928398a418820,0xc52cc56882372127,0xc5a8221a507214cd]
private def roots19 : List Extension := [⟨2283,16,0xa62d09718ad18402⟩]
private def tape19 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 19 [])),gens19,((roots19).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case19 : Advances ((models 5).getD 19 []) (models 6) := by
  apply row gens19 roots19 tape19
  all_goals decide +kernel

private def gens20 : List ℕ := [0x115a928398a418820,0xc5a92838443214cd,0xc52d09394c418440]
private def roots20 : List Extension := [⟨948,4,0xc8c1a833c6a495c4⟩,
  ⟨2283,17,0xf641c7418ad00861⟩,
  ⟨2292,16,0xe6220a7906d284c2⟩,
  ⟨2459,19,0x108bcad31dc918801⟩,
  ⟨2461,18,0xa84420194cd72127⟩,
  ⟨2647,17,0xd58d8913c0821427⟩,
  ⟨2711,18,0xe6056023c6d3a046⟩,
  ⟨2962,21,0xf1a8f00112b7482c⟩,
  ⟨2964,22,0x127444d1808151de8⟩,
  ⟨3060,19,0x116c8e443c2a58a06⟩]
private def tape20 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 20 [])),gens20,((roots20).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case20 : Advances ((models 5).getD 20 []) (models 6) := by
  apply row gens20 roots20 tape20
  all_goals decide +kernel

private def gens21 : List ℕ := [0x115a928398a418820,0xc52cee408232b486,0xc5a909711a610c01]
private def roots21 : List Extension := [⟨877,3,0xc58c2f020a74b5c6⟩,
  ⟨948,4,0xc8c1a133dca11464⟩,
  ⟨2270,13,0x3885505a1c9698a4⟩,
  ⟨2290,15,0x7625eb81845191a0⟩,
  ⟨2459,14,0x6594e372a2c12428⟩,
  ⟨2478,16,0xf8c062018ad41dc9⟩,
  ⟨2484,20,0x1183d09714cd18820⟩,
  ⟨2647,15,0xd58d8913c2821407⟩,
  ⟨2667,18,0x831d7108ca97b844⟩,
  ⟨2955,19,0x34a0b03300750562⟩]
private def tape21 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 21 [])),gens21,((roots21).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case21 : Advances ((models 5).getD 21 []) (models 6) := by
  apply row gens21 roots21 tape21
  all_goals decide +kernel

private def gens22 : List ℕ := [0xc4254b38824198ad,0x83a92c58da130082]
private def roots22 : List Extension := [⟨748,18,0xb609e00b8c941487⟩,
  ⟨755,16,0x11805e21a5c531d0d⟩,
  ⟨861,17,0xc580a923c626a0c7⟩,
  ⟨1267,19,0x122390d1ae0533d42⟩,
  ⟨2001,19,0x125c14f3204303829⟩,
  ⟨3571,20,0xb84871635c7424c5⟩,
  ⟨4056,22,0xf4846762a258124e⟩]
private def tape22 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 22 [])),gens22,((roots22).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case22 : Advances ((models 5).getD 22 []) (models 6) := by
  apply row gens22 roots22 tape22
  all_goals decide +kernel

private def gens23 : List ℕ := [0x73092f62dd08a82d,0x102b50e1804722d4f]
private def roots23 : List Extension := [⟨750,19,0x1158de0094e4699c9⟩,
  ⟨2286,22,0x121162c6ae0640483⟩,
  ⟨2289,21,0xc6a232740045a4c7⟩]
private def tape23 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 5).getD 23 [])),gens23,((roots23).map Extension.x)

set_option exponentiation.threshold 5000 in
theorem case23 : Advances ((models 5).getD 23 []) (models 6) := by
  apply row gens23 roots23 tape23
  all_goals decide +kernel

end Green51Frame19
#print axioms Green51Frame19.case18
#print axioms Green51Frame19.case19
#print axioms Green51Frame19.case20
#print axioms Green51Frame19.case21
#print axioms Green51Frame19.case22
#print axioms Green51Frame19.case23
