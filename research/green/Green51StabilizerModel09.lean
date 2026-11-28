import Green51StabilizerOrders

/-! # Affine stabilizer certificate for model 9 -/

open Finset Green51StabilizerColors Green51StabilizerWitnesses Green51StabilizerOrders
open Green51TwentyLabelCount
namespace Green51ModelStabilizers
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev table : ℕ := 0xffc96fd3cdfb7aaf98f1f6935f466ef2209f0d52eee3bec160ea507e8a5ce7b98e54c3e30a4e1fffde356dcc0dda86ad8731d76f5d59aed3dc9d1292cf1fbcdea0cbac7c959cc6458c4b03c2f64c003fbefc3bc098ba4ffb8ba4b7a60b553bb315cb1e07afd6ead235ab652a9909a68cda4796a23f1a0caa9f0039df589bb3f99464965a094afb92e9c901c78e2ae8cdf58a992886c98770d8585683c318136a7effc7c0a77a4c078b9b77a5f755047316371e386fd516d20a6b66d69936668f2647a9623ce60c955f03c5df675bb005945b5659f54ac452ea3501f84e2914cdca4a9ad486f6477324586943c0e413553fca93d3f23b795398ce3690a346513223630d6d2ee042c15f2a53828a6327ba7254fc2309b21fc01e3691cc321a8551870e176ca1599113df6112ad0f1c40de9f0baf8095a30646704b3c02f5b00000
private theorem table_ok : TableOK 9 table := by decide +kernel

private abbrev anchors0 : Finset Point := ∅
private abbrev pass0_0 : Round :=
  ⟨1000000007,1000000007,0xe0e0e0c0c0c080a0e080a0a0c0a08100c0a0a0a0e0c0c080e0a0c0a08080a080e080e0a0a0c0a0a0e0a0a080a0a0a08080c0e08080c0a080a0c08080a080808100a080c0e080a0a0c080c0a0a0a0a080a0e080a0c080a08080a0a0a0a0808080c0c0c0a0808080a080a08080c0a08080a0808080a080c08080c0a0808080a00,0xde7b80f80f859e79659e79679e0f8⟩

private theorem colors0 : Stable 9 anchors0 0xde7b80f80f859e79659e79679e0f8 := by
  have p0 : Stable 9 anchors0 0x0 := initial (by decide +kernel)
  have p1 := advance pass0_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors1 := insert (0 : Point) anchors0
private abbrev maps0 : List (Point × ℕ) :=
  [(0,0x9ca307b9ac5a928398a418820),(12,0x999506b9e05c4443c8682a42c),(14,0x7a46c98030216474194b889ae),(16,0x798ac0826e20c4b42627549b0) ]

private theorem count0 : mass 9 anchors0 = 4 * mass 9 anchors1 :=
  Green51StabilizerOrders.step 0 maps0 4 colors0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass1_0 : Round :=
  ⟨1000000007,1000000007,0xe120e10100c0c0a12080e0a0c0e08140c0e0a0e120c1008120a100a080c0a0c1208120a0a100a0e0e0e0a0c0e0a0e080c0c120808100a0c0a10080c0e080c08100e081012080e0a1008100a0a0e0a0c0a12080e10080e080c0a0e0a0a0c080c100c100a080c080e080e080c100a0c080e080c080a0c0c0c08100a0c0c080e00,0x6e8a822822abe2ada2e36a09a286dc⟩

private theorem colors1 : Stable 9 anchors1 0x6e8a822822abe2ada2e36a09a286dc := by
  have p0 : Stable 9 anchors1 0x1 := initial (by decide +kernel)
  have p1 := advance pass1_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors2 := insert (1 : Point) anchors1
private abbrev maps1 : List (Point × ℕ) :=
  [(1,0x9ca307b9ac5a928398a418820),(19,0x894e7c1ac3c4c85a4642ca60) ]

private theorem count1 : mass 9 anchors1 = 2 * mass 9 anchors2 :=
  Green51StabilizerOrders.step 1 maps1 2 colors1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass2_0 : Round :=
  ⟨1000000007,2013265921,0x2612261010240c222a08260a0c26082c240e220e122410202a0a280a08240a242a082a0a0a280a26260e220c0e220e20240c2a0808280a242210200c0e200c20102608282a08260a10201022220e220c0a2a0826280826080c220e22220c200c10241022200c200e08260824280a24080e200c20220c240c08280a2424082600,0x9197b4d7bd6925e35632dbeba00e57⟩
private abbrev pass2_1 : Round :=
  ⟨167772161,943718401,0x41f238070d176c95113d013707a5803343343545ca282fa5d64ecd39f0f27f6fba2c37b6735d5e54768cf3ec79e58ad7f72c85a574316e1d895208b1b8e7c4da291a1213cd3a4abcec49e05cded44954661a6002ce0a5a85000ff41d22d28357dd166273773f89389f4d1bd4a6c58abfdf4f5fb139545048655aebd694178d00,0xb763f3ad4262339a83df87b4367061⟩

private theorem colors2 : Stable 9 anchors2 0xb763f3ad4262339a83df87b4367061 := by
  have p0 : Stable 9 anchors2 0x81 := initial (by decide +kernel)
  have p1 := advance pass2_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  have p2 := advance pass2_1 table_ok p1 (by decide +kernel) (by decide +kernel)
  exact p2

private theorem last_count : mass 9 anchors2 = 1 :=
  finish colors2 (by decide +kernel)

theorem order9 : symmetryCount 9=8 := by
  rw [←root,count0,count1,last_count]

end Green51ModelStabilizers
#print axioms Green51ModelStabilizers.order9
