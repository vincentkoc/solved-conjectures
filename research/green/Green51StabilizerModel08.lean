import Green51StabilizerOrders

/-! # Affine stabilizer certificate for model 8 -/

open Finset Green51StabilizerColors Green51StabilizerWitnesses Green51StabilizerOrders
open Green51TwentyLabelCount
namespace Green51ModelStabilizers
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev table : ℕ := 0xfee14fd6eafa8dff9021f73a7f4b59f356cf0d92efc79ec487ebab2e824ce61cae5934e2701e1fffdf1d4dc92adb71fd8fe1d6c67d5499d2aacd1252ce3b9cdb47ca572c9d8cc7e0ac46f4c38c1c003fbfd81bc57fbbb4ab83b4b6032b58ccb26f9b1e07aefecad712aa927a91d9a725fa4aa1a3494a0c6a9e2419dabf9a48a99c7497ff29470c93939901c78f02c8c8d28b6e788e1986d9f8556182b54813aa7fdbe7c5407bb757838b7600d758f3726c671e386efd36d72d6a918691e66726064a9e634ab60c555e27e5da805a4b559c4b57fcd5473353906501f84f0134c8ed4b6d848e2646da04555e42b6b413953ee2b3d6d53a8e03901e3739834b663355330dad2fc462c4b82ba8d28273261f52590b2273e21fc01f1eb1c9151b72018fde16c58154a612a931126d0e3860db780a54d09db307e35046cb038fe00000
private theorem table_ok : TableOK 8 table := by decide +kernel

private abbrev anchors0 : Finset Point := ∅
private abbrev pass0_0 : Round :=
  ⟨1000000007,1000000007,0xc0e0e080e0c0c0a0e0a0c080a0a08100c0a0e0c0c0a0a080c0c0a0a0a0a08080c0e0c0a080a0c0a0e0a0a0a0c080808080e080a0e080a0808080c080c08080810080e0a080c0a0a0e0c080a080a0a080c080a0a0e0a0808080a0a08080a0a080c0c08080a0a0a0a0a080a080a080a080c08080c08080808080a080a0a080a00,0xe1e7b8e38e1e79ee1e7b879e79e7b8⟩

private theorem colors0 : Stable 8 anchors0 0xe1e7b8e38e1e79ee1e7b879e79e7b8 := by
  have p0 : Stable 8 anchors0 0x0 := initial (by decide +kernel)
  have p1 := advance pass0_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors1 := insert (0 : Point) anchors0
private abbrev maps0 : List (Point × ℕ) :=
  [(0,0x9ca307b9ac5a928398a418820),(6,0x9ac8e7c1a790928600311a8a6),(9,0x9a04e83daa910cb8806c09ca9),(13,0x74a2934c0c20e020bcab520ed),(14,0x82913480c35c9f1234476142e),(15,0x84653024c55a1ca3b58410c2f),(16,0x7b2530192542dc75362220470),(19,0x16307b5cc52d2741a4320453) ]

private theorem count0 : mass 8 anchors0 = 8 * mass 8 anchors1 :=
  Green51StabilizerOrders.step 0 maps0 8 colors0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass1_0 : Round :=
  ⟨1000000007,1000000007,0xc0e120c12100c0a120e0c080a0a0c140c0a1210100e0a0810100a0a0a0a0c0c10120c0a080a100e0e0a0e0e100c08080c12080a0e080e0c0808100c100c08081008120e0c100a0a1210080a080a0e0c0c080e0e120e08080c0e0a08080a0e0c101008080a0a0e0e0a080e0c0e0c0a08100c080c08080c0c080a0c0e0e0c0a00,0xaf6a0209a0a8a2aae8aabab6a36a1c⟩

private theorem colors1 : Stable 8 anchors1 0xaf6a0209a0a8a2aae8aabab6a36a1c := by
  have p0 : Stable 8 anchors1 0x1 := initial (by decide +kernel)
  have p1 := advance pass1_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors2 := insert (2 : Point) anchors1
private abbrev maps1 : List (Point × ℕ) :=
  [(2,0x9ca307b9ac5a928398a418820),(4,0x9c98f839b141ccb524a209060),(18,0x4902d839eb194d154ce264900) ]

private theorem count1 : mass 8 anchors1 = 3 * mass 8 anchors2 :=
  Green51StabilizerOrders.step 2 maps1 3 colors1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass2_0 : Round :=
  ⟨1000000007,1000000009,0x240e2a0c2a10240a12260c200a220c2c240a2a10280e220810280a220a220c24102a0c2208221026260a260e280c20080c2a08220e200e242008280c280c200828082a0e2410220a1228082208220e242408260e2a0e20080c260a2008220e24102808200a220e262208260c260c22081024082408200c24200a240e260c2200,0xcef8af84886d882cc1aa4aaf04db50⟩

private theorem colors2 : Stable 8 anchors2 0xcef8af84886d882cc1aa4aaf04db50 := by
  have p0 : Stable 8 anchors2 0x2001 := initial (by decide +kernel)
  have p1 := advance pass2_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors3 := insert (1 : Point) anchors2
private abbrev maps2 : List (Point × ℕ) :=
  [(1,0x9ca307b9ac5a928398a418820),(12,0x491706b9e18aa63298f240980) ]

private theorem count2 : mass 8 anchors2 = 2 * mass 8 anchors3 :=
  Green51StabilizerOrders.step 1 maps2 2 colors2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass3_0 : Round :=
  ⟨1000000007,1000000007,0x248aa60ca610248612a2882086220ca82486a610a40e228410a4862286220ca010a68822842210a22686a20ea40c20840ca684228a200ea02084a40ca40c2084a4082a8a248c9e0a8e28089e089e8a24a008268a2a8a9c0888260a9c089e8a248c28089c0a9e8a269e08268826889e088c2408a0089c88249c0a248a26889e00,0xc75f2c1bc088d959c16804baad42a9⟩
private abbrev pass3_1 : Round :=
  ⟨1000000009,880803841,0x61ca0ef61b7b5201cbab38c9dc060e781d9f6dee8ed1cae4d155c6aa253c73c2556fe1321b011f9c70510f8b810526aac064f6e68b1f35170075bd20211053f17dde06dfd514b39f3b58c53506e02082249c1b984a32c91ac67caf01a1eb84c95ca38fd7d25d1ecd65afbcdd027d37b11878eecf137c96b5345986be0fea9c00,0xd6b92c04c0e220d8251116a3f3aa70⟩

private theorem colors3 : Stable 8 anchors3 0xd6b92c04c0e220d8251116a3f3aa70 := by
  have p0 : Stable 8 anchors3 0x20c1 := initial (by decide +kernel)
  have p1 := advance pass3_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  have p2 := advance pass3_1 table_ok p1 (by decide +kernel) (by decide +kernel)
  exact p2

private theorem last_count : mass 8 anchors3 = 1 :=
  finish colors3 (by decide +kernel)

theorem order8 : symmetryCount 8=48 := by
  rw [←root,count0,count1,count2,last_count]

end Green51ModelStabilizers
#print axioms Green51ModelStabilizers.order8
