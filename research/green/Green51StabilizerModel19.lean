import Green51StabilizerOrders

/-! # Affine stabilizer certificate for model 19 -/

open Finset Green51StabilizerColors Green51StabilizerWitnesses Green51StabilizerOrders
open Green51TwentyLabelCount
namespace Green51ModelStabilizers
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev table : ℕ := 0xffbfdfd750fa682f8a2ff6a11f46bcf376ef1bc3ee677ecadaebb08e97a5e779be5b36e2ae4e0649dfe4bdd2e6da334d8f99d6fa7d430ad32d8d1e75ce3c1ccf6ccbebec9213c722dc5e80c2f52c03ffbe1b3bcd1ebbcccb9061b705fb5cf2b2d20b018dafc39ad094aa146a8deba6dd5a4178a30aaa1c079e4059c8a89b97a995d7975e995944928969043b8f98f8d5228a4f08885d86863844ce8351c819b17e24c7cee17bf337939e773a075f0d72edf702726ffc66d36b6a2b968e1466e2a642876335561ff85e7fa5cb575ba85596285761655abb52b69507c44fa704d6dd4a70f48ba246b9c44731436e341a4e3f8023d4af3a57d389d0369ee34543334913183c2e5882c9252b8f72945a27464258c92291b205b61fdb41d1191a0cb18c6616c58140f51312711d8a0e03e0cc930bd41091ec071d205d7f02cad00000
private theorem table_ok : TableOK 19 table := by decide +kernel

private abbrev anchors0 : Finset Point := ∅
private abbrev pass0_0 : Round :=
  ⟨1000000007,1000000007,0x120c0a0c0a0c0e0c0e0c0a0c0e0c0a080e0c0a0c0e080a0c0a0c0e080a080a0c0c0c0c080c0c08080c08080c0c08080808080c0c0c0808080c080808080808080a0c0e0c0a0c0e080e0c0a080a080a0c0e0c0a080a0c0a080a0c0a080a080a08080c0c080c08080808080c08080808080c0808080808080808080808080c0800,0xcc5cf3cf39b3cda173cf3cf3cf36b3⟩

private theorem colors0 : Stable 19 anchors0 0xcc5cf3cf39b3cda173cf3cf3cf36b3 := by
  have p0 : Stable 19 anchors0 0x0 := initial (by decide +kernel)
  have p1 := advance pass0_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors1 := insert (1 : Point) anchors0
private abbrev maps0 : List (Point × ℕ) :=
  [(1,0x9ca307b9ac5a928398a418820),(10,0x24a6b445a580522330ee78d40) ]

private theorem count0 : mass 19 anchors0 = 2 * mass 19 anchors1 :=
  Green51StabilizerOrders.step 1 maps0 2 colors0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass1_0 : Round :=
  ⟨1000000007,1000000007,0x120c0e100a0c121012100a0c12100a0812100a0c120c0a0c0a0c120c0a080e1010100c08101008080c080c100c080c0c080810100c080c0c100c08080c0c08080a0c12100a0c120c12100a080e0c0a0c12100a080e100a080a0c0e0c0a080e0c0c100c08100c08080808100c08080c0c0c080c0c08080c0c0c0c08080c100800,0xeecefbefbdfbeebb3befbefbefb83b⟩

private theorem colors1 : Stable 19 anchors1 0xeecefbefbdfbeebb3befbefbefb83b := by
  have p0 : Stable 19 anchors1 0x40 := initial (by decide +kernel)
  have p1 := advance pass1_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors2 := insert (9 : Point) anchors1
private abbrev maps1 : List (Point × ℕ) :=
  [(9,0x9ca307b9ac5a928398a418820),(18,0x9a6307b9ac5aa48398a418820) ]

private theorem count1 : mass 19 anchors1 = 2 * mass 19 anchors2 :=
  Green51StabilizerOrders.step 9 maps1 2 colors1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass2_0 : Round :=
  ⟨1000000007,1000000007,0x2a24262822242a282a2822242a2822202a2822242a24222422242a242220262810100c08101008080c080c100c080c0c080810100c080c0c100c08080c0c080822242a2822242a242a282220262422242a2822202628222022242624222026240c100c08100c08080808100c08080c0c0c080c0c08080c0c0c0c08080c100800,0x526514514594503a14514514514714⟩

private theorem colors2 : Stable 19 anchors2 0x526514514594503a14514514514714 := by
  have p0 : Stable 19 anchors2 0x80000000000040 := initial (by decide +kernel)
  have p1 := advance pass2_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors3 := insert (0 : Point) anchors2
private abbrev maps2 : List (Point × ℕ) :=
  [(0,0x9ca307b9ac5a928398a418820),(2,0x5ca2519dac9a9287120678022),(3,0x9c8c4431ae3a92f5c4b000823),(4,0x7ca27995ac1a928809c059824),(5,0x7ca13391ab1292088dc861825),(6,0x1ca2e5c1ac7a928280e299026),(7,0x5c9c3289af229268ce0860027),(8,0x3ca117b9ab629209988510c28),(11,0x3c980289a88293134c8f70c2b),(12,0x5ca6833da28a92523a033802c),(14,0x9c8ef801a3329248aca86082e),(15,0x5c886431a7729239c6051002f),(16,0x1c8ab719b3029228bce861030),(17,0x1488c719a74292383e6059431),(19,0x1c802431b02a92b7c4ee31033) ]

private theorem count2 : mass 19 anchors2 = 15 * mass 19 anchors3 :=
  Green51StabilizerOrders.step 0 maps2 15 colors2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass3_0 : Round :=
  ⟨1000000007,1000000009,0xa62426a49e242aa4a62822a0a628229ca62822a0a62422a09e242aa09e2026a48c100c848c10088488080c8c88080c888408108c88080c888c0c0884880c088422a0a62822a0a6242aa49e2026a09e242aa49e2026a49e2022a0a224229ca2240c8c88081088840808848c0c0884880c0c84880c0884880c0c8884080c8c8400,0xaf7adb82b5e06fce4e80e3ab3a0cad⟩

private theorem colors3 : Stable 19 anchors3 0xaf7adb82b5e06fce4e80e3ab3a0cad := by
  have p0 : Stable 19 anchors3 0x80000000000043 := initial (by decide +kernel)
  have p1 := advance pass3_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors4 := insert (2 : Point) anchors3
private abbrev maps3 : List (Point × ℕ) :=
  [(2,0x9ca307b9ac5a928398a418820),(7,0x249d0645af5a9261207329c20),(12,0x8ca70391a25a92578d0e33020),(15,0x7489014da75a923614d143c20) ]

private theorem count3 : mass 19 anchors3 = 4 * mass 19 anchors4 :=
  Green51StabilizerOrders.step 2 maps3 4 colors3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass4_0 : Round :=
  ⟨2013265921,985661441,0x9b2426999e191fa49b282295a61d179ca61d17a09b2422959e191fa0932026998c0501848110087988f8018c7d080c7d7908108188f80188810c08798801f88417a0a61d22959b241fa49e15269593242a9993201ba49e1522959724179ca2190c817d08058884f80879810cf88488010184880108797d0c018884f80c817900,0x548435717636bdb294f30e6313a856⟩

private theorem colors4 : Stable 19 anchors4 0x548435717636bdb294f30e6313a856 := by
  have p0 : Stable 19 anchors4 0x80000000004043 := initial (by decide +kernel)
  have p1 := advance pass4_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private theorem last_count : mass 19 anchors4 = 1 :=
  finish colors4 (by decide +kernel)

theorem order19 : symmetryCount 19=240 := by
  rw [←root,count0,count1,count2,count3,last_count]

end Green51ModelStabilizers
#print axioms Green51ModelStabilizers.order19
