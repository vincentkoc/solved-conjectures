import Green51StabilizerOrders

/-! # Affine stabilizer certificate for model 12 -/

open Finset Green51StabilizerColors Green51StabilizerWitnesses Green51StabilizerOrders
open Green51TwentyLabelCount
namespace Green51ModelStabilizers
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev table : ℕ := 0xfe015fcfdefaab2f8579f7aeff5524f3048f1f83eef00ec0cbea5a7e8a6ce75fae5a31e3f5de1096df37cddcb7db9dbd9610d6986d464dd2321d0ceacfc69cd3a2cb6cec9905c6693c4958c2c34c03ffbfc8cbd347bb62bb99e0b6676b49bdb2cd1b031aaf399adc52ab93ea96f5a6963a46a8a23c4a0c0f9efe59c02e9a54298a899751f95ad493fb8910738e0f08cf3b8aa578859c87a0a855c1830ad81f667ff737d0b87b5d479a1f7658974a4272f2e700e56f0666dfad6bac16950a66a9c645576203b60ff05ec1a5c3d15a6bd58976576e05592b53c475138c4e30f4ccc44a9a848663479f54563e4335241c993e3ea3cc213a94d3868637910356db333b731c7c2ecff2c3342a6582899327605259ce23ca2213691f0831df481ba24195ef16a79145b2120de10f150ff960d05d0b53109afa0656c04aa702fcb00000
private theorem table_ok : TableOK 12 table := by decide +kernel

private abbrev anchors0 : Finset Point := ∅
private abbrev pass0_0 : Round :=
  ⟨1000000007,1000000007,0xa100c0c100a080c0a0a0c0a0e0a0e080e0e0e080a0a080a0c0a0c080a08080c0c0c0c0a0c0c0a080c0a0c0c0a0808080e0808080c0a0c08080c0a080808080a100a0c0c0a080c080a0e0a080a0a080a0a0a0c0a0a0a0a080a0808080c0a08080c080a08080c0c0a0e080808080a0808080a080c0a0808080c08080a08080a00,0xee9659ee9efba7b67bee9efbefb67b⟩
private abbrev pass0_1 : Round :=
  ⟨1000000007,1000000007,0x9297cdbc97922fcdaeaed9ae40ae401340404013aeae13ae2192bc57928f57bcbccd9592cdbc9208d9aed9d9ae13131340131313d9aed91357bc921f2f571f929792bccd923fcd2fae40ae13aeae13aeaeaed9aeaeaeae13928f572f21922f57cd2f92082fcd95924013131313ae131313ae13d9ae131313bc571f92572f9200,0xce6659ce6eba9b3673ce6eb3cf367a⟩

private theorem colors0 : Stable 12 anchors0 0xce6659ce6eba9b3673ce6eb3cf367a := by
  have p0 : Stable 12 anchors0 0x0 := initial (by decide +kernel)
  have p1 := advance pass0_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  have p2 := advance pass0_1 table_ok p1 (by decide +kernel) (by decide +kernel)
  exact p2

private abbrev anchors1 := insert (0 : Point) anchors0
private abbrev maps0 : List (Point × ℕ) :=
  [(0,0x9ca307b9ac5a928398a418820),(5,0x19a1152d8d73d283c80498825),(12,0x7ae30998a090d22239a75202c),(13,0x53a111c80534d2222d877a02d) ]

private theorem count0 : mass 12 anchors0 = 4 * mass 12 anchors1 :=
  Green51StabilizerOrders.step 0 maps0 4 colors0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass1_0 : Round :=
  ⟨1000000007,1000000007,0xe100c10140a08100a0e100a0e0e12080e1212080a0e0c0a100a0c0c0e0808100c10100a0c100e08100a0c100e08080c1208080c100a0c0c08100e08080c0c0a140a0c100e080c0c0a120e080a0e0c0a0a0e100a0a0e0e080e08080c100a080c0c0c0e080810100a1208080c0c0a080c0c0a08100e08080c0c0c0c0a080c0e00,0xc8b4d3c0b76c5f04f2c0bb32cb04cf⟩

private theorem colors1 : Stable 12 anchors1 0xc8b4d3c0b76c5f04f2c0bb32cb04cf := by
  have p0 : Stable 12 anchors1 0x1 := initial (by decide +kernel)
  have p1 := advance pass1_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors2 := insert (1 : Point) anchors1
private abbrev maps1 : List (Point × ℕ) :=
  [(1,0x9ca307b9ac5a928398a418820),(9,0x1ca11539ac5bc24118a899d20),(16,0x249213b9ac58a23798b342a00),(17,0x44829139ac59e13518a323e20) ]

private theorem count1 : mass 12 anchors1 = 4 * mass 12 anchors2 :=
  Green51StabilizerOrders.step 1 maps1 4 colors1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass2_0 : Round :=
  ⟨1000000007,943718401,0xe2824102c0a08280a26280a260e12200e2a2a08220e0c221022240c260808280c28280a24100e2010222410260808241220200c280a0c2408282608200c0c222c0a0c280e20240c22120e200a26240a220e10220a262608260808241022200c240c0e200828280a2a0808240c22200c240a08280e20200c240c0c2208242600,0x1bc44adb8500b6a6059bc9d00e059⟩
private abbrev pass2_1 : Round :=
  ⟨754974721,1000000007,0x1bad9b42eed2b2f5e66731bf81c07c3a6a7371bbe45e025ae979e758cb8b0c5ac666e9581a39aa8bcb75163ab721ab9de48bb2a4b0ed2b8c96c29b32378873ea0dbee0c34d7baf24cf0fe8d8488ae2054ff914d7e461cd55d12230adfa5551523e24b022c3609234c99e163d94a29028219079d69a391434f856f5d6423c6500,0xea1ad670f900c3b13133c44d1b5b8e⟩

private theorem colors2 : Stable 12 anchors2 0xea1ad670f900c3b13133c44d1b5b8e := by
  have p0 : Stable 12 anchors2 0x81 := initial (by decide +kernel)
  have p1 := advance pass2_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  have p2 := advance pass2_1 table_ok p1 (by decide +kernel) (by decide +kernel)
  exact p2

private theorem last_count : mass 12 anchors2 = 1 :=
  finish colors2 (by decide +kernel)

theorem order12 : symmetryCount 12=16 := by
  rw [←root,count0,count1,last_count]

end Green51ModelStabilizers
#print axioms Green51ModelStabilizers.order12
