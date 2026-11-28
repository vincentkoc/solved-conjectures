import Green51StabilizerOrders

/-! # Affine stabilizer certificate for model 6 -/

open Finset Green51StabilizerColors Green51StabilizerWitnesses Green51StabilizerOrders
open Green51TwentyLabelCount
namespace Green51ModelStabilizers
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev table : ℕ := 0xfef94fd557fb98ff834cf6327f59e4f353cf0fffefdf9ec73aeabe2e9121e714ae4b89e2751e1d92df239dc8fada422d9ee1d7e8ad4449d2891d1252ce054cda97cb64fc8c8cc6ce7c5624c3afcc003fbf3c1bc902ba5dab9f19b7f72b45b1b2969b13aaae1acadb6fab7b7a8d74a6d1fa57dca3b04a01c79ee6c9d4af9b877982b4962df9581c934c490e078fc018c6c28aa1a890d9870b284a71826a981c6a7f3fe7c93d7a5e579f2677f4d7458e72956713956e1936db506b78868d4b66d20657e363b3b601f85ee535d4905b8485828b562e055823534fb50e384fc3e4c6fd4aa25490e64708d44a4e4269641c553efab3d5683b9b03837336318359db3350330fc02fdc62c7052abdd2911e2717524bb62276e21dad1f2061c8c51a41d19ede17eb514476128ae1126d0e06b0daa80b67008cb306cd80561b03ac300000
private theorem table_ok : TableOK 6 table := by decide +kernel

private abbrev anchors0 : Finset Point := ∅
private abbrev pass0_0 : Round :=
  ⟨1000000007,1000000007,0xe0e0e0a0c0c0c10100c0c080a0a0a0a0c0c080c0c080808080c0c080c080c080c080c0c0e0a0a0a0a0e0e0a0c0c08080c0c0c080c0808080808080808080808100c0c0c0e0a0a0a0a0a0a0a080c0c080c08080808080c080c0c0808080808080e0a0a0a080c08080c080c080a0a0a0a0808080c0c0808080808080808080800,0xce7430c30c30c30dd38e38e3830c3⟩

private theorem colors0 : Stable 6 anchors0 0xce7430c30c30c30dd38e38e3830c3 := by
  have p0 : Stable 6 anchors0 0x0 := initial (by decide +kernel)
  have p1 := advance pass0_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors1 := insert (8 : Point) anchors0
private abbrev maps0 : List (Point × ℕ) :=
  [(8,0x9ca307b9ac5a928398a418820),(17,0x9c9107b9ac5a931398a418820) ]

private theorem count0 : mass 6 anchors0 = 2 * mass 6 anchors1 :=
  Green51StabilizerOrders.step 8 maps0 2 colors0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass1_0 : Round :=
  ⟨1000000007,1000000007,0x1212120e101010141410100c0e0e0e0e0c0c080c0c080808080c0c080c080c08100c1010120e0e0e0e12120e10100c0c0c0c0c080c080808080808080808080814101010120e0e0e0e0e0e0e0c10100c0c08080808080c080c0c080808080808120e0e0e0c100c0c100c100c0e0e0e0e0808080c0c0808080808080808080800,0x1e73471c71c71c71ce9e79e79c71c7⟩

private theorem colors1 : Stable 6 anchors1 0x1e73471c71c71c71ce9e79e79c71c7 := by
  have p0 : Stable 6 anchors1 0x1000000000000 := initial (by decide +kernel)
  have p1 := advance pass1_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors2 := insert (3 : Point) anchors1
private abbrev maps1 : List (Point × ℕ) :=
  [(3,0x9ca307b9ac5a928398a418820),(4,0x5ca226b1ee98028398a32412a),(5,0x1122a7b9ac4c168398722cc01),(6,0x7922a12601735689146734c0c),(7,0x74a225026b7b02820ca63c12d),(18,0x922a635cf8256831c6594c02) ]

private theorem count1 : mass 6 anchors1 = 6 * mass 6 anchors2 :=
  Green51StabilizerOrders.step 3 maps1 6 colors1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass2_0 : Round :=
  ⟨1000000007,1000000007,0x12122a261010282c2c28100c26260e0e2424080c24200808080c24200c082420100c2828120e2626262a120e28280c0c24240c082420080808082020080820202c2810102a260e0e0e0e26260c1028240c0820200808242024240808202008082a260e0e24280c0c100c28240e0e2626080820240c0820202020080820200800,0xcd8dc9249249833278618607349260⟩

private theorem colors2 : Stable 6 anchors2 0xcd8dc9249249833278618607349260 := by
  have p0 : Stable 6 anchors2 0x1000000080000 := initial (by decide +kernel)
  have p1 := advance pass2_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors3 := insert (0 : Point) anchors2
private abbrev maps2 : List (Point × ℕ) :=
  [(0,0x9ca307b9ac5a928398a418820),(11,0x54a2273d8d04c2831ca41c12b) ]

private theorem count2 : mass 6 anchors2 = 2 * mass 6 anchors3 :=
  Green51StabilizerOrders.step 0 maps2 2 colors2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass3_0 : Round :=
  ⟨1000000007,1004535809,0x128ea6268c1028a8a828108826a28a0ea0240888249c84080888a0208808249c8c0c28a4128aa22626a68e0ea4280c8824a08808a02008848408209c08849c202ca48c10a6260e8a8a0e26a20c8ca4248808209c0884a02024a084089c200884a6260e8a24a4880c1088a4248a0e26a208849c248808209c9c200884209c8400,0x6bc1e62669896da988f3cf3358924a⟩

private theorem colors3 : Stable 6 anchors3 0x6bc1e62669896da988f3cf3358924a := by
  have p0 : Stable 6 anchors3 0x1000000080003 := initial (by decide +kernel)
  have p1 := advance pass3_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors4 := insert (1 : Point) anchors3
private abbrev maps3 : List (Point × ℕ) :=
  [(1,0x9ca307b9ac5a928398a418820),(2,0x99629635cf5aa0831e4418440),(12,0x99e2d126015a9c8914c41bd80),(15,0x99a2e0c1225a9a82c8e41b1e0) ]

private theorem count3 : mass 6 anchors3 = 4 * mass 6 anchors4 :=
  Green51StabilizerOrders.step 1 maps3 4 colors3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass4_0 : Round :=
  ⟨167772161,469762049,0x127189266f10288ba80bee8809a28aeca007e688079c84e6086b83206b08247f8cea0ba4f08aa2092689710e87280c6b24836b088320086784e6039ce6849c030fa48ceea609ec8a6d0e26850c6f87246b08207f0867832007a084e69c03e68489260e6d24876b0cee88a4078aec09a2e6849c0788e6039c7f200867207f6700,0xecd6a4b7a5f5a9cadb7e18150c1a3c⟩

private theorem colors4 : Stable 6 anchors4 0xecd6a4b7a5f5a9cadb7e18150c1a3c := by
  have p0 : Stable 6 anchors4 0x1000000080103 := initial (by decide +kernel)
  have p1 := advance pass4_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private theorem last_count : mass 6 anchors4 = 1 :=
  finish colors4 (by decide +kernel)

theorem order6 : symmetryCount 6=96 := by
  rw [←root,count0,count1,count2,count3,last_count]

end Green51ModelStabilizers
#print axioms Green51ModelStabilizers.order6
