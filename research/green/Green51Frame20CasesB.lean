import Green51FrameRowEvidence

/-! # One-point extensions to 20 sites, cases 7 through 12 -/

open Green51FrameRows Green51FrameCatalogue Green51FrameTraversal
namespace Green51Frame20
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def gens6 : List ℕ := [0xc8a928398a418820,0x125a928398a418820,0xb640cd28861720e9,0xc5bc23039092988d,0xc5c1a62086149d0e]
private def roots6 : List Extension := [⟨948,1,0xb644cd2886149d0e⟩,
  ⟨1393,4,0xb7c9c8398ad08860⟩,
  ⟨1637,7,0xc928603a1222be06⟩,
  ⟨3162,5,0xf74a2839065099a0⟩,
  ⟨3611,11,0xc5a928398a418820⟩,
  ⟨3625,12,0xc5a928398a418820⟩,
  ⟨3931,13,0xc5a928398a418820⟩]
private def tape6 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 6 [])),gens6,((roots6).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence6 : Evidence ((models 6).getD 6 []) (models 7) := by
  refine ⟨gens6,roots6,tape6,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case6 : Advances ((models 6).getD 6 []) (models 7) := evidence6.advances

private def gens7 : List ℕ := [0xc8a928398a418820,0x125a928398a418820,0xb6244d53a0533ce3,0xc59490428c16812f]
private def roots7 : List Extension := [⟨948,2,0xb63c89895d01350a⟩,
  ⟨1398,4,0xb7cda5325c800443⟩,
  ⟨3591,14,0xc5a928398a418820⟩,
  ⟨3630,15,0xc5a928398a418820⟩]
private def tape7 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 7 [])),gens7,((roots7).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence7 : Evidence ((models 6).getD 7 []) (models 7) := by
  refine ⟨gens7,roots7,tape7,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case7 : Advances ((models 6).getD 7 []) (models 7) := evidence7.advances

private def gens8 : List ℕ := [0x125a928398a418820,0xc8a5e740ccd080a4]
private def roots8 : List Extension := [⟨948,3,0xc90cb13b5e9728c1⟩,
  ⟨1393,4,0xb2be6d0b88c32643⟩,
  ⟨1849,8,0xc7a5d2881a629023⟩,
  ⟨2002,9,0xc54860315a24ae2e⟩,
  ⟨2270,5,0xb925e740ccd080a4⟩,
  ⟨2293,11,0x116250a7848569862⟩,
  ⟨2395,5,0x97cda0284c4620f2⟩,
  ⟨2868,6,0x11900307b88d29909⟩,
  ⟨2873,14,0x12580307b88d29909⟩]
private def tape8 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 8 [])),gens8,((roots8).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence8 : Evidence ((models 6).getD 8 []) (models 7) := by
  refine ⟨gens8,roots8,tape8,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case8 : Advances ((models 6).getD 8 []) (models 7) := evidence8.advances

private def gens9 : List ℕ := [0x125a928398a418820,0xc5b4d03a88228dcf,0xc5bdc838043215a6]
private def roots9 : List Extension := [⟨1831,8,0xc5b930508c469423⟩,
  ⟨2829,13,0xc8a0a3539e20c0ed⟩,
  ⟨2855,14,0xb63930508c469423⟩]
private def tape9 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 9 [])),gens9,((roots9).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence9 : Evidence ((models 6).getD 9 []) (models 7) := by
  refine ⟨gens9,roots9,tape9,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case9 : Advances ((models 6).getD 9 []) (models 7) := evidence9.advances

private def gens10 : List ℕ := [0x125a928398a418820,0xc59490428c16812f,0xc58870425a03054e,0xc5b90f228e148db0,0xc8846f315c04094d]
private def roots10 : List Extension := [⟨948,3,0xc92026525ed2c4e2⟩,
  ⟨1393,7,0xc385b05aa43445cf⟩,
  ⟨1849,10,0xc939471260440daf⟩,
  ⟨2002,9,0xc32e0d709e74c64a⟩,
  ⟨2270,5,0x11939e8384a4188cd⟩,
  ⟨2293,12,0xd204709a6515b10e⟩,
  ⟨2873,15,0xc59de90b94d408b0⟩]
private def tape10 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 10 [])),gens10,((roots10).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence10 : Evidence ((models 6).getD 10 []) (models 7) := by
  refine ⟨gens10,roots10,tape10,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case10 : Advances ((models 6).getD 10 []) (models 7) := evidence10.advances

private def gens11 : List ℕ := [0x125a928398a418820,0xc590b0429a03052f,0xc5bd0e124e1515b0]
private def roots11 : List Extension := [⟨1393,9,0xc315516ac6f4ba12⟩,
  ⟨2417,15,0x125b4498114743ca1⟩]
private def tape11 : List (ℕ × ℕ) :=
  frameTape% (labels ((models 6).getD 11 [])),gens11,((roots11).map Extension.x)

set_option exponentiation.threshold 5000 in
def evidence11 : Evidence ((models 6).getD 11 []) (models 7) := by
  refine ⟨gens11,roots11,tape11,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem case11 : Advances ((models 6).getD 11 []) (models 7) := evidence11.advances

end Green51Frame20
#print axioms Green51Frame20.case6
#print axioms Green51Frame20.case7
#print axioms Green51Frame20.case8
#print axioms Green51Frame20.case9
#print axioms Green51Frame20.case10
#print axioms Green51Frame20.case11
