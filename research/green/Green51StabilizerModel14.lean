import Green51StabilizerOrders

/-! # Affine stabilizer certificate for model 14 -/

open Finset Green51StabilizerColors Green51StabilizerWitnesses Green51StabilizerOrders
open Green51TwentyLabelCount
namespace Green51ModelStabilizers
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev table : ℕ := 0xffffffd613fb968f9084f74b8f5d54f322ff1bc3ef44eedda2eb2d9e9b35e7f09e56e5e399ee1072dec72dc59edaae5d8309d6735d4ed9d21a2d084ece7c3cce2fca154c88b8c6c84c4568c2a13c03ffbf38abda66bb51db9cf1b78cdb5121b3e5ab17b6af83bad1d7abeaca9740a737ca5a90a35eba1c079e0079c9eb9a69098f7c96b40942ac92dd79043b8ebb68c25a8ad21884cd860f18491d8266680f8a7f0757d9997b6e279f0e77b32752de73da5714496fbc46d2286bd53694bf670836596f6361461ff85e3f85ca145a56f58c83568bf5415352e28507c44e8494c1a54aede487324630e44ae24259940c753fc003d5ec3ba973937b3774735eab331d03183c2f7b12de5d2b126298ca27cf62551a23a612138d1ef8d1c6611a91a180f6164ca14d261225d10bb10e43c0cdd00a2ab08b4706f7b04697029ec00000
private theorem table_ok : TableOK 14 table := by decide +kernel

private abbrev anchors0 : Finset Point := ∅
private abbrev pass0_0 : Round :=
  ⟨1000000007,1000000007,0x140c0c080c0c0c0c0c0c0c0c0c0c0c080c0c0c080c0c08080c0c08080808080c0c0c0c0c0c080c0c0c0c0c080c080c08080c080c08080c080c080808080808080c0c0c0c0c0c0c080c080c0c080c080c0c080c080c08080808080c0808080808080c0c0c0c0c08080c0c08080c0808080c08080808080808080808080c080800,0xf3c6fcf3cf1bf3cf3cf3cf3cf3cf3c⟩

private theorem colors0 : Stable 14 anchors0 0xf3c6fcf3cf1bf3cf3cf3cf3cf3cf3c := by
  have p0 : Stable 14 anchors0 0x0 := initial (by decide +kernel)
  have p1 := advance pass0_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors1 := insert (12 : Point) anchors0
private abbrev maps0 : List (Point × ℕ) :=
  [(12,0x9ca307b9ac5a928398a418820),(17,0x9c9907b9b15a928398a418820) ]

private theorem count0 : mass 14 anchors0 = 2 * mass 14 anchors1 :=
  Green51StabilizerOrders.step 12 maps0 2 colors0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass1_0 : Round :=
  ⟨1000000007,1000000007,0x1810100c10101010101010101010100c0c0c0c080c0c08080c0c08080808080c10101010100c10101010100c100c100c080c080c08080c080c08080808080808101010101010100c100c10100c100c100c080c080c08080808080c08080808080c10101010100c0c10100c0c100c0c0c0c08080808080808080808080c080800,0xdf7837df7de1df7df7df7df7df7df7⟩

private theorem colors1 : Stable 14 anchors1 0xdf7837df7de1df7df7df7df7df7df7 := by
  have p0 : Stable 14 anchors1 0x1000000000000000000 := initial (by decide +kernel)
  have p1 := advance pass1_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors2 := insert (0 : Point) anchors1
private abbrev maps1 : List (Point × ℕ) :=
  [(0,0x9ca307b9ac5a928398a418820),(1,0x5b62f81e4c98883714c942801),(2,0x50e24724ec9aded4424628402),(3,0x3ca2f9994c4248b8382d28803),(4,0x74a297cccc42a0b2b4e010c24),(5,0x4a22f53a0c5b4929886709805),(6,0x48e2f72a0c6ac9391d0209406),(7,0x722245244c935eb1c26530407),(8,0x4962f94e0c3888a734cb08c08),(9,0x12e24834cc41df22cd4170c09),(10,0x59a2f3c24c14c8e1a5a54040a),(11,0x99624925ac509e7341c81840b),(13,0x91a249a56c71de22c1434040d),(14,0x9862431dac821e9929621940e),(15,0x58a302350c31d2e2cd4090c2f),(16,0x93a2f4cd0c328822b4e158c10),(18,0x38e2f5c14c6b8933244828412),(19,0x1222f6c1cc5a8922a4e330413) ]

private theorem count1 : mass 14 anchors1 = 18 * mass 14 anchors2 :=
  Green51StabilizerOrders.step 0 maps1 18 colors1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass2_0 : Round :=
  ⟨1000000007,1000000007,0x3028100c10102828101028282828100c0c0c242024240808242408080808202410102828282410102828100c100c28242024080c080824200c082020202008082828101010102824100c282824280c100c0824202420080820200c08080820200c10282828280c0c28280c0c100c242424200808080820200808202024200800,0x69aedab9a6bc69a69a69a6ae69a68e⟩

private theorem colors2 : Stable 14 anchors2 0x69aedab9a6bc69a69a69a6ae69a68e := by
  have p0 : Stable 14 anchors2 0x1000000000000000002 := initial (by decide +kernel)
  have p1 := advance pass2_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors3 := insert (4 : Point) anchors2
private abbrev maps2 : List (Point × ℕ) :=
  [(4,0x9ca307b9ac5a928398a418820),(15,0x1362921dcc9ae039150f32820) ]

private theorem count2 : mass 14 anchors2 = 2 * mass 14 anchors3 :=
  Green51StabilizerOrders.step 4 maps2 2 colors2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass3_0 : Round :=
  ⟨1000000007,1000000007,0xaca4100c8c8c28281010a4a428288c8888882420a0a008082424848408089ca01010a4a428248c8ca4a4100c8c882824202484880808a09c888420209c9c0808a4a410108c8c2824100ca4a42428888c88842420a09c08082020888408089c9c0c10a4a428288888a4a40c0c8c8824242420848408089c9c84842020a09c0800,0x1459054c516514514514516314517c⟩

private theorem colors3 : Stable 14 anchors3 0x1459054c516514514514516314517c := by
  have p0 : Stable 14 anchors3 0x1000000000003000002 := initial (by decide +kernel)
  have p1 := advance pass3_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors4 := insert (1 : Point) anchors3
private abbrev maps3 : List (Point × ℕ) :=
  [(1,0x9ca307b9ac5a928398a418820),(2,0x58e267a50c9a9cd3c0a490440),(3,0x52233788ec941ab4b82429860),(5,0x99a2a7adac740e24c8241a0a0),(6,0x9162e7b56c540474cc2440cc0),(7,0x6a2257a46c9394b140c4984e0),(8,0x3c2327b8ac48d61999a450900),(9,0x3ae217b4ac40a1234dc450d20),(10,0x1862778a6c848a95b90469940),(11,0x116287a4cc54e476c06470560),(13,0x39a237a4ac74a625c104505a0),(14,0x4062279e4c84cc96a864595c0),(16,0x32229795cc90c2b99da412a00),(18,0x3062b7b5cc829093cca410e40),(19,0x962d7ba0c52c6741a4448a60) ]

private theorem count3 : mass 14 anchors3 = 15 * mass 14 anchors4 :=
  Green51StabilizerOrders.step 1 maps3 15 colors3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass4_0 : Round :=
  ⟨998244353,1000000007,0x9e96100c8c8c1a1a0202a4a428287e7a7a7a2420a0a0f5f51616848408088e920202a4a428247e7e9696100c8c881a16121684880808928e7a7620209c9cf5f5a4a402027e7e2824100c9696161a888c88841612928e080820207a76f5f59c9c0c1096961a1a8888a4a4f9f97e7a242424207676f5f59c9c84841212928e0800,0xa69d30ea95f55e9c145d4506517d9b⟩

private theorem colors4 : Stable 14 anchors4 0xa69d30ea95f55e9c145d4506517d9b := by
  have p0 : Stable 14 anchors4 0x1000000000003000102 := initial (by decide +kernel)
  have p1 := advance pass4_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors5 := insert (2 : Point) anchors4
private abbrev maps4 : List (Point × ℕ) :=
  [(2,0x9ca307b9ac5a928398a418820),(7,0x94e307a96c6b923114c441c20),(11,0x53a307c8ec14d266a0642ac20),(13,0x72a307cc4c3c92558d0433420) ]

private theorem count4 : mass 14 anchors4 = 4 * mass 14 anchors5 :=
  Green51StabilizerOrders.step 2 maps4 4 colors4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass5_0 : Round :=
  ⟨167772161,943718401,0x748710e88c6deb0bd3eea4852809546b6b50052081a0e6cb07e76584e4087f68eed385a409246f54876cec0c6d880be7e307846908e4687f506720019c7dcbe685a4eed36f540924ec0c876c07eb698c8865e703687f08e420015067cbe69c7d0cec6c87eb0b8869a485cfea546b24050520674ce6cb7d9c658403e38364e400,0x886a4b3f47aa023de1166cdb910c79⟩

private theorem colors5 : Stable 14 anchors5 0x886a4b3f47aa023de1166cdb910c79 := by
  have p0 : Stable 14 anchors5 0x1000000000003005102 := initial (by decide +kernel)
  have p1 := advance pass5_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private theorem last_count : mass 14 anchors5 = 1 :=
  finish colors5 (by decide +kernel)

theorem order14 : symmetryCount 14=4320 := by
  rw [←root,count0,count1,count2,count3,count4,last_count]

end Green51ModelStabilizers
#print axioms Green51ModelStabilizers.order14
