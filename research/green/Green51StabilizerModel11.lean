import Green51StabilizerOrders

/-! # Affine stabilizer certificate for model 11 -/

open Finset Green51StabilizerColors Green51StabilizerWitnesses Green51StabilizerOrders
open Green51TwentyLabelCount
namespace Green51ModelStabilizers
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev table : ℕ := 0xffc5cfc437fa794f9ffff6f42f5729f348af0ce1ee9e7ed18ceb22fe8a44e7af9e4292e2131e195ade5f9ddd92dbe31d865ad76e7d4e8cd2d2fd1544cf042cc829cab8ac93e1c635cc5b37c3894c00ffbe201bda6abb9c9b81a2b711fb4974b2ad7b12bcaf7baacfd1aac72a9419a64a4a5ccfa3f6ca07079fba49c3cf9a06c99807968ba950d19337290b198ee1f8d6748b5d788dbc87d018456a826c981ea27e2fe7da957b9367815d771e07498b72a28712436f7456cf2e6ac8d694e66645b65c3063f93607f85fb5b5c3305a093598f8568455502e5338d50be64eee04d68b4b52848d4347dfe445954263641e5d3fca33c4c83a76b39f0036fbd357d63347530c1e2e9182d1732b2d028abb27a062426d221ce219a51e5061dd6d1bece186a51761814e7312dd0115bb0f0bd0c8d60ab750931e063a305bc80386b00000
private theorem table_ok : TableOK 11 table := by decide +kernel

private abbrev anchors0 : Finset Point := ∅
private abbrev pass0_0 : Round :=
  ⟨1000000007,1000000007,0xe0c0c120c0c0a0a0e0a0c080e08080a0e0c0c0a0e0a0c0808080a0a0a0c080a080c0c080c0a0c0a0e0c0a08080c0c080c0c08080a080a080c0a0c0a080808080e0c0c0a0a0a08080c0c0a0a0a080c0a0e08080a08080a0a0a0a08080e08080a0c080c080e0c0a08080a080a08080808080c0c08080a080a0a080a0808080800,0xb91baeb9556ebaebae45145146ebae⟩

private theorem colors0 : Stable 11 anchors0 0xb91baeb9556ebaebae45145146ebae := by
  have p0 : Stable 11 anchors0 0x0 := initial (by decide +kernel)
  have p1 := advance pass0_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors1 := insert (13 : Point) anchors0
private abbrev maps0 : List (Point × ℕ) :=
  [(13,0x9ca307b9ac5a928398a418820),(14,0x99d88535d14bd70914c418440) ]

private theorem count0 : mass 11 anchors0 = 2 * mass 11 anchors1 :=
  Green51StabilizerOrders.step 13 maps0 2 colors0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass1_0 : Round :=
  ⟨1000000007,1000000007,0x120c1012100c0e0a120a100812080c0a120c100a120a10080c080e0a0e0c0c0a0c0c1008100a100a120c0e080c0c1008100c0c080e080e08100a100a0c080c08120c100a0e0a0c08100c0e0a0e08100a12080c0a0c080e0a0e0a0c0812080c0a10081008120c0e080c0a0c0a0c080c080c0c10080c0a0c0a0e080e080c080c00,0x416410426310410410596596590410⟩

private theorem colors1 : Stable 11 anchors1 0x416410426310410410596596590410 := by
  have p0 : Stable 11 anchors1 0x40000000000000000000 := initial (by decide +kernel)
  have p1 := advance pass1_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors2 := insert (3 : Point) anchors1
private abbrev maps1 : List (Point × ℕ) :=
  [(3,0x9ca307b9ac5a928398a418820),(4,0x9994b639af845092c8e320820),(5,0x61268539a98840230e472be0b),(6,0x515809b9a20c16f21c7232628),(7,0x60c314b9aa44c40910c53be0b),(18,0x51e01139b3031eb1948692628) ]

private theorem count1 : mass 11 anchors1 = 6 * mass 11 anchors2 :=
  Green51StabilizerOrders.step 3 maps1 6 colors1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass2_0 : Round :=
  ⟨1000000007,1000000007,0x2a0c102a1024260a122228082a080c222a0c1022122228080c20260a260c0c220c242808280a10222a0c0e200c2428081024240826080e20280a10220c2024082a0c10220e2224081024260a260810222a080c220c20260a0e2224082a080c22102028082a0c0e20240a0c220c2024080c242808240a0c2226080e200c202400,0x30b7df7d99df7df7df2e8a3584c30c⟩

private theorem colors2 : Stable 11 anchors2 0x30b7df7d99df7df7df2e8a3584c30c := by
  have p0 : Stable 11 anchors2 0x40000000000000080000 := initial (by decide +kernel)
  have p1 := advance pass2_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors3 := insert (0 : Point) anchors2
private abbrev maps2 : List (Point × ℕ) :=
  [(0,0x9ca307b9ac5a928398a418820),(1,0x1494f839ab64509398a41cc01),(2,0xc92b639af8222a398a418262),(19,0x490c5b9b07a551398a418453) ]

private theorem count2 : mass 11 anchors2 = 4 * mass 11 anchors3 :=
  Green51StabilizerOrders.step 0 maps2 4 colors2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass3_0 : Round :=
  ⟨1000000007,1000000007,0x2a8810a610a026868e22a408a6088822a60c8c228e22a4080c9c268626880c9e8824a408a40a8c222a880e9c0ca0288410a0248426840e9ca40a8c228820a0082a88109e0e9e24848c24a20aa2088c22a60888228820a20a0e9e24842a840c9e8c20a408a60c8a2024860c9e0c9c24840ca0288424860c9ea2088a208820a000,0x4f1de7dec642502527e58810273c2b⟩
private abbrev pass3_1 : Round :=
  ⟨1000000009,880803841,0x106c302498bc6ca60ad987713844cf731308b873f7199d3e8bf8b5a699de95a0276628cfe06a4ab9ca69ab340d2ab7411a4ece415872f8ca0a4601b9196f8de642b78b02511c1c2f03b4205578d84aa7853861a78cf46deb76f3ce2f34f7f019bd7f837fcb2e63795f127be1485a60ac23e249ac518491aebea1ac794bbae800,0xd2bf7e170727bc9aa1aed9858f465⟩

private theorem colors3 : Stable 11 anchors3 0xd2bf7e170727bc9aa1aed9858f465 := by
  have p0 : Stable 11 anchors3 0x40000000000000080003 := initial (by decide +kernel)
  have p1 := advance pass3_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  have p2 := advance pass3_1 table_ok p1 (by decide +kernel) (by decide +kernel)
  exact p2

private theorem last_count : mass 11 anchors3 = 1 :=
  finish colors3 (by decide +kernel)

theorem order11 : symmetryCount 11=48 := by
  rw [←root,count0,count1,count2,last_count]

end Green51ModelStabilizers
#print axioms Green51ModelStabilizers.order11
