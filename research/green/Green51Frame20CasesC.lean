import Green51FrameRowEvidence

/-! # One-point extensions to 20 sites, cases 13 through 18 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame20
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens12 : List ℕ := [0xc304a31220b4b9ea,0xc4a90b808a4004cd]
private def roots12 : List Extension := [⟨2395,11,0xf5c861121c969486⟩,
  ⟨4012,16,0xc5a928398a418820⟩]
private def tape12 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 12 [])),gens12,((roots12).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence12 : Evidence ((models 6).getD 12 []) (models 7) := by
  refine ⟨gens12,roots12,tape12,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case12 : Advances ((models 6).getD 12 []) (models 7) := evidence12.advances

private def gens13 : List ℕ := [0x115a90e48443698a4,0xc83d097348508062,0xc83d09714cd18820,0xc52d28398a408062]
private def roots13 : List Extension := [⟨875,6,0x128bdc838462291a6⟩,
  ⟨2481,13,0xf94443019a54b907⟩,
  ⟨3625,13,0xf4a22c919a500c41⟩,
  ⟨4015,16,0xa9c50e48823694c4⟩,
  ⟨4017,17,0xc5a928398a418820⟩]
private def tape13 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 13 [])),gens13,((roots13).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence13 : Evidence ((models 6).getD 13 []) (models 7) := by
  refine ⟨gens13,roots13,tape13,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case13 : Advances ((models 6).getD 13 []) (models 7) := evidence13.advances

private def gens14 : List ℕ := [0xc52d0970823694c4,0xb530a66882372127]
private def roots14 : List Extension := [⟨875,13,0xc8a9c72212678602⟩,
  ⟨3950,17,0xd30970729e88ce4c⟩]
private def tape14 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 14 [])),gens14,((roots14).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence14 : Evidence ((models 6).getD 14 []) (models 7) := by
  refine ⟨gens14,roots14,tape14,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case14 : Advances ((models 6).getD 14 []) (models 7) := evidence14.advances

private def gens15 : List ℕ := [0x968187404d07944b,0xc7c12838440694c4]
private def roots15 : List Extension := [⟨875,5,0xf74845390689998d⟩,
  ⟨1637,15,0xc5356448cce83ce5⟩,
  ⟨1701,14,0x1218a2f81d256b906⟩,
  ⟨1848,5,0x112910c9002a719af⟩,
  ⟨2047,6,0xb2920c9086e40409⟩,
  ⟨2473,11,0xf9454568c294004e⟩,
  ⟨2478,13,0x10944ea7840568c46⟩,
  ⟨3967,18,0xc5a928398a418820⟩,
  ⟨4005,19,0xc5a928398a418820⟩]
private def tape15 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 15 [])),gens15,((roots15).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence15 : Evidence ((models 6).getD 15 []) (models 7) := by
  refine ⟨gens15,roots15,tape15,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case15 : Advances ((models 6).getD 15 []) (models 7) := evidence15.advances

private def gens16 : List ℕ := [0xb628a66a12e18801,0xc5a928391a608062]
private def roots16 : List Extension := [⟨882,14,0xc5a8ee4846233485⟩,
  ⟨3954,18,0x12721eb83480094c2⟩]
private def tape16 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 16 [])),gens16,((roots16).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence16 : Evidence ((models 6).getD 16 []) (models 7) := by
  refine ⟨gens16,roots16,tape16,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case16 : Advances ((models 6).getD 16 []) (models 7) := evidence16.advances

private def gens17 : List ℕ := [0xc83dc7414cd00443,0xc49d6f50c0430825]
private def roots17 : List Extension := [⟨885,14,0x128a0654b601239e2⟩,
  ⟨2486,6,0x108c9ee48ca20182d⟩,
  ⟨3965,18,0x109c5c748861290cd⟩,
  ⟨3966,20,0xc5a928398a418820⟩,
  ⟨4007,21,0xc5a928398a418820⟩]
private def tape17 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 17 [])),gens17,((roots17).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence17 : Evidence ((models 6).getD 17 []) (models 7) := by
  refine ⟨gens17,roots17,tape17,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case17 : Advances ((models 6).getD 17 []) (models 7) := evidence17.advances

end Green51Frame20
#print axioms Green51Frame20.case12
#print axioms Green51Frame20.case13
#print axioms Green51Frame20.case14
#print axioms Green51Frame20.case15
#print axioms Green51Frame20.case16
#print axioms Green51Frame20.case17
