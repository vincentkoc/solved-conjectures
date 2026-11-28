import Green51StabilizerOrders

/-! # Affine stabilizer certificate for model 10 -/

open Finset Green51StabilizerColors Green51StabilizerWitnesses Green51StabilizerOrders
open Green51TwentyLabelCount
namespace Green51ModelStabilizers
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev table : ℕ := 0xfe477fdc94fa71cf9ffff7769f4f8af3402f0ce1ef224ecac7eb14fe89ace613ae59d9e2251e1ab2dfe3adc6d9dbd51d85b2d6d24d55c7d2e4fd16acce869cd08acab02c93e1c7b77c4394c381cc00ffbf9c2bc121bbaa9b824ab6adcb523fb29b7b1154aef91ad772aacfaa9419a7c8fa446ca3fe4a07079e38f9db6c9a0e4998079709194872933fa90b198f5dc8cd3f8b6b788e54866c285e21825a981d4a7f93d7c1de7ba56782b576a23752c072948711ab6ef6e6d78d6ac05694e667c706449363f1b607f85e3705db935a01b598f85706e5488d5330550be64f5234cdc04b64848eab4663d45ede4255641db53e4883dc6b3a7e339f003779634f75334fd30c1e2f2db2ca382b1b028953261c525926222ae21a4d1fec51c6261bdae1854d16ddb1553812eb0116530e8960d0750abfd0931e07b880436b038e300000
private theorem table_ok : TableOK 10 table := by decide +kernel

private abbrev anchors0 : Finset Point := ∅
private abbrev pass0_0 : Round :=
  ⟨1000000007,1000000007,0xe0c0c120e0c080a0a0c0c0a0a0c080a0e0c0c0a0a0c0c0a0a08080a0e08080a0c080c080c0c0c080c0c0c080c080c080c0c080808080c080c0c0c08080808080e0c0c0a0a08080a0e0c080a0a080c0a0a0c080a0a08080a0a08080a0a0c080a080c0c080c0c0c080c080808080808080c080c080c08080808080c0808080800,0x7b979e7adb5e79e79ec5ee5e79e79e⟩

private theorem colors0 : Stable 10 anchors0 0x7b979e7adb5e79e79ec5ee5e79e79e := by
  have p0 : Stable 10 anchors0 0x0 := initial (by decide +kernel)
  have p1 := advance pass0_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors1 := insert (5 : Point) anchors0
private abbrev maps0 : List (Point × ℕ) :=
  [(5,0x9ca307b9ac5a928398a418820),(18,0x115884b5d152df0392461cc20) ]

private theorem count0 : mass 10 anchors0 = 2 * mass 10 anchors1 :=
  Green51StabilizerOrders.step 5 maps0 2 colors0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass1_0 : Round :=
  ⟨1000000007,1000000007,0x120c0c16120c080e0e0c0c0e0e0c080e120c0c0e0e0c0c0e0e08080e1208080e0c0c10080c1010080c1010080c0c10080c100c08080c10080c101008080c0c08120c0c0e0e08080e120c080e0e080c0e0e0c080e0e08080e0e08080e0e0c080e081010080c1010080c0c0c08080c0c080c0c10080c0c0c08080c1008080c0c00,0x14e1451509851451459c50c5145145⟩

private theorem colors1 : Stable 10 anchors1 0x14e1451509851451459c50c5145145 := by
  have p0 : Stable 10 anchors1 0x40000000 := initial (by decide +kernel)
  have p1 := advance pass1_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors2 := insert (0 : Point) anchors1
private abbrev maps1 : List (Point × ℕ) :=
  [(0,0x9ca307b9ac5a928398a418820),(1,0x1494f839ab64509398a41cc01),(2,0x7c804639a14c1463c4ab9a062),(3,0x8c96f239aa988c93a0b00b003),(4,0x5ca61339af8a4703b0a250104),(6,0x149511b9a063c93384a882566),(8,0x49260b9b17ce033b0a252c88),(9,0x5ca6c039a3891ea384a881849),(10,0x8482f139a3411893ccb15980a),(11,0x2486f8b9a1342693b0a25200b),(12,0x24870539a033c483acb38a42c),(15,0x8c9634b9b09a004388aa604cf),(16,0x2486c439b332c2a3bca04c450),(17,0x7c8109b9a349168388aa61831),(19,0x492c5b9b07a22a398a418453) ]

private theorem count1 : mass 10 anchors1 = 15 * mass 10 anchors2 :=
  Green51StabilizerOrders.step 0 maps1 15 colors1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass2_0 : Round :=
  ⟨1000000007,1000000009,0x2a0c0c2e2a0c08260e24240e0e24200e1224240e0e24240e260808262a0808260c2428080c28280824101020240c102024100c20200c10200c282808082424082a0c0c26260808261224200e0e20240e0e24200e0e20200e26080826260c0826082828080c282808240c0c20200c0c20240c1020240c0c200824280808242400,0xcb7a285c0ef25d75f2332e685e85e9⟩
private abbrev pass2_1 : Round :=
  ⟨1004535809,1000000007,0x2c5e7353798c52bfbdd50e76bd454f7611d50e76bd459e76e86b3411793d52bf4cc4df8ffae5b1cc76e996d8767b06d876e947d8277b06d84cc7df8f0ca6bedc2c5e73269b3d52bf11d53076bd679e76bdd53076bd674f76e86b34829b8c52bf6ec7df8ffae5b142761047d8277b28d8761096d8767b28d86ec4df8f0ca6be00,0x5ba28e0dbc1d75ec1881228d68d54⟩

private theorem colors2 : Stable 10 anchors2 0x5ba28e0dbc1d75ec1881228d68d54 := by
  have p0 : Stable 10 anchors2 0x40000002 := initial (by decide +kernel)
  have p1 := advance pass2_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  have p2 := advance pass2_1 table_ok p1 (by decide +kernel) (by decide +kernel)
  exact p2

private abbrev anchors3 := insert (1 : Point) anchors2
private abbrev maps2 : List (Point × ℕ) :=
  [(1,0x9ca307b9ac5a928398a418820),(3,0x648447b9b352d263a0b00c460),(10,0x348827b9a81852c3ccb15c140),(11,0x44a117b9a608d333b0a251160) ]

private theorem count2 : mass 10 anchors2 = 4 * mass 10 anchors3 :=
  Green51StabilizerOrders.step 1 maps2 4 colors2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass3_0 : Round :=
  ⟨1000000007,1000000007,0xa60c0caa2a8884260ea0a00e8a24208a8e24248a0ea0a00e26848426a60808a2882428840ca4a408248c8c20a00c109ca0100c9c20888c200ca4a408842424842a888826a20808a28e24208a0e9ca00e0ea09c0e8a20208aa20808a22688842608a4a40888282884a00c0c9c2088882024888c20a00c0c9c8424288408a0a000,0x194925634862d52c67205b6d821c9⟩
private abbrev pass3_1 : Round :=
  ⟨2013265921,167772161,0xcc0d190669843aaf4c4f7dcf53b2464b8234d2ea4c715bcf73b0f18d0b95a1dcbd66f89810a2a3daeaaf5927d0e2d042d0cf2342bb5e1783c80203188c2229b145a3e45044c30fe91667f64301f1eabf01de3dbfe216b4dac1232f274f5f1569c6306c255e501c748554b2f24f913b177e138cb6857690f26841d35240b8f400,0xe420d22d5854e07236e8ef378cc7b1⟩

private theorem colors3 : Stable 10 anchors3 0xe420d22d5854e07236e8ef378cc7b1 := by
  have p0 : Stable 10 anchors3 0x400000c2 := initial (by decide +kernel)
  have p1 := advance pass3_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  have p2 := advance pass3_1 table_ok p1 (by decide +kernel) (by decide +kernel)
  exact p2

private theorem last_count : mass 10 anchors3 = 1 :=
  finish colors3 (by decide +kernel)

theorem order10 : symmetryCount 10=120 := by
  rw [←root,count0,count1,count2,last_count]

end Green51ModelStabilizers
#print axioms Green51ModelStabilizers.order10
