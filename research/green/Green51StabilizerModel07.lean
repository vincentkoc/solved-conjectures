import Green51StabilizerOrders

/-! # Affine stabilizer certificate for model 7 -/

open Finset Green51StabilizerColors Green51StabilizerWitnesses Green51StabilizerOrders
open Green51TwentyLabelCount
namespace Green51ModelStabilizers
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev table : ℕ := 0xff27cfda97fa467f8c8cf710ff59e4f2714f0fffeefd1ec73aeb9cae9121e6ca2e4449e3ab9e1252de011dc8fadb60ad9ee1d6362d4b89d3579d1d92cfdbccd557caba7c834cc7ecfc5624c28d4c003fbe1e9bc902bb7f2b9f19b629ab4a71b3481b1c6aafc44ad4afaaa5fa82b4a7f37a57dca292ca01c79f3849db6f9a59f98d74970f79581c926ec90e078ee298c6c28b832890d986d5a845b183b41813aa7e1d67c93d7b7cd79f26762a574a4e734be71c556fc7b6d4906aa606828b67f08657e362913601f85f3bb5db505a5a058d4b570c855823526d350e384ee164c6fd4b80d490e646d654458e43b7e413953f2433daa83a45838cb337130359db3272b30fc02efee2c7052b9f52911e26c9d2447623a862126d1e02e1c8c51b63519ede1635d14bb61354611dad0fd830d5680ab980837307ef00561b028eb00000
private theorem table_ok : TableOK 7 table := by decide +kernel

private abbrev anchors0 : Finset Point := ∅
private abbrev pass0_0 : Round :=
  ⟨1000000007,1000000007,0xe0e0c0a0c0c0a100e0c0c080a080c08080c0a0c0a0a0c0a0e0c0c080e0808080c080e0c0a0a080a0a0c0c080e0c08080a0e0c0a0c080a080a0808080a0808080c0c0e0c0a0a0c0a0e0808080a0c08080e0a080a08080a080a0c08080a080c080a0a080a080c0a080e080c080a08080808080a0c0a0a080a0a0808080a080800,0xc30c26560815aeb0f0c30c30c30c30⟩

private theorem colors0 : Stable 7 anchors0 0xc30c26560815aeb0f0c30c30c30c30 := by
  have p0 : Stable 7 anchors0 0x0 := initial (by decide +kernel)
  have p1 := advance pass0_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  exact p1

private abbrev anchors1 := insert (10 : Point) anchors0
private abbrev maps0 : List (Point × ℕ) :=
  [(10,0x9ca307b9ac5a928398a418820),(11,0x38c10635cf52d33104922a226) ]

private theorem count0 : mass 7 anchors0 = 2 * mass 7 anchors1 :=
  Green51StabilizerOrders.step 10 maps0 2 colors0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass1_0 : Round :=
  ⟨1000000007,1000000007,0xe0e100e0c0c0e1412100c080e0c0c08080c0e100a0a100e12100c08120c08080c0812100a0a0c0e0e100c08121008080a0e100e0c080e0c0e0c08080e0c08080c0c12100a0a100e120c08080e1008080e0a0c0e08080e0c0e1008080e0c0c080a0a0c0e080c0e0c120c0c080e0c080808080e100a0a0c0e0e0c08080e0c0800,0xf3ce8238358eda877aebaf3cf3cf3c⟩
private abbrev pass1_1 : Round :=
  ⟨1004535809,1000000009,0xe6beea8ec132d5e2ecb6a53bae5ddf0ec09913b36084ea8e3997df0e0cb586845a31a8b36084828ecc97df0e0c4f86027ebeea8ec198d5e00b4ebf3bae5d770e5a99a8b36084ea8e392f770eeb4f8602e656828e5998d5e00bb6bf3bae5ddf0e7e56828e5932d512ec4ea53bae5d770ec03113b36084828ecc2f770eebb58600,0xd4640a0ee22725fb104101861b5d75⟩

private theorem colors1 : Stable 7 anchors1 0xd4640a0ee22725fb104101861b5d75 := by
  have p0 : Stable 7 anchors1 0x1000000000000000 := initial (by decide +kernel)
  have p1 := advance pass1_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  have p2 := advance pass1_1 table_ok p1 (by decide +kernel) (by decide +kernel)
  exact p2

private abbrev anchors2 := insert (0 : Point) anchors1
private abbrev maps1 : List (Point × ℕ) :=
  [(0,0x9ca307b9ac5a928398a418820),(1,0x114d07b9ac5a9274464324c01),(2,0x8d107b9ac5a93131c8590262),(19,0x10f07b9ac5a9268a07228453) ]

private theorem count1 : mass 7 anchors1 = 4 * mass 7 anchors2 :=
  Green51StabilizerOrders.step 0 maps1 4 colors1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev pass2_0 : Round :=
  ⟨1000000007,1000000007,0xe26280e240c0e2c2a100c200e242408200c0e280a22280e122824082a0c0820240812280a22240e0e2824082a1008200a26280e24080e24260c08200e2420080c242a10220a10262a0c08200e282008260a0c260820260c0e282008260c0c20220a0c260824260c12242408260c082008202610220a0c26260c08200e242000,0xbac7c1e6983cd9c3134e3095555709⟩
private abbrev pass2_1 : Round :=
  ⟨2013265921,469762049,0xc820b43a5d9c8bddc90ce1623588d54e607676dc528a3f5b85332900bd29ed76579e40a697468442daad7e551fb9b7cce784d3941ebb792e4f933af19f494422f19fb2727ec685f89735d61242d612c2a44730514118cf15e994e7bd4bc9456e39c185e19e6d993de0bc764ccb858aa9772b46c6e84cefc9f1d4f56c033500,0xd626d4ed6467eb3661bd0a6c5663e3⟩

private theorem colors2 : Stable 7 anchors2 0xd626d4ed6467eb3661bd0a6c5663e3 := by
  have p0 : Stable 7 anchors2 0x1000000000000002 := initial (by decide +kernel)
  have p1 := advance pass2_0 table_ok p0 (by decide +kernel) (by decide +kernel)
  have p2 := advance pass2_1 table_ok p1 (by decide +kernel) (by decide +kernel)
  exact p2

private theorem last_count : mass 7 anchors2 = 1 :=
  finish colors2 (by decide +kernel)

theorem order7 : symmetryCount 7=8 := by
  rw [←root,count0,count1,last_count]

end Green51ModelStabilizers
#print axioms Green51ModelStabilizers.order7
