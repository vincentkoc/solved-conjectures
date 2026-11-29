import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 8 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 8
private abbrev a0 : List Word := []

private abbrev a1 := (32 : Word)::a0
private theorem stable0 : Stable h a0 0x4080000000002000000000001020000000000000000000020000200000000200080000400000000010000001000400100000810004080 := by
  have r0 : Stable h a0 0x4080000000002000000000001020000000000000000000020000200000000200080000400000000010000001000400100000810004080 := initial (by decide +kernel)
  exact r0
private theorem step0 : order h a0=order h a1 :=
  fixed 32 stable0 (by decide +kernel)

private abbrev a2 := (16 : Word)::a1
private theorem stable1 : Stable h a1 0x25a360e003800ed81090e143854ad83857b25ec57b243807bd9ec04b141000ed83b60e01a050e243894a003897015c0970143b67001c3657 := by
  have r0 : Stable h a1 0x4080000000002000000000001020000000000000000000020006000000000200080000400000000010000001000400100000810004080 := initial (by decide +kernel)
  have r1 : Stable h a1 0x25a360e003800ed81090e143854ad83857b25ec57b243807bd9ec04b141000ed83b60e01a050e243894a003897015c0970143b67001c3657 := Green51ColumnGroup.refine 1961792007 r0 (by decide +kernel)
  exact r1
private abbrev maps1 : List (Word × ℕ) :=
  [(16,0x27e1720f43f807637a2fc1f066e5624e47e846676a6ec5e0a5e9528d4bd8856b5aadc9d0e4ed42cc4fc8c46f4aeccdc0),
   (48,0xad6bd285c9588de9daa54b506e67e246c5684ee5ea6647602f63f207c1780fe1fa274370ec6fc2c4cd48ccedcae44f40)]
private theorem step1 : order h a1=2*order h a2 :=
  step 16 maps1 2 stable1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a3 := (7 : Word)::a2
private theorem stable2 : Stable h a2 0x660835e857a15e0d1b15e577ad450cbd5bec4fad3e677a13e0cfa14fb51a12f0cbc32f84095afc4bd9f9857b10a562998ab4bc30a8428363 := by
  have r0 : Stable h a2 0x4080000000002000000000001020000000000000000000020006000000000200080000400000000500000001000400100000810004080 := initial (by decide +kernel)
  have r1 : Stable h a2 0x660835e857a15e0d1b15e577ad450cbd5bec4fad3e677a13e0cfa14fb51a12f0cbc32f84095afc4bd9f9857b10a562998ab4bc30a8428363 := Green51ColumnGroup.refine 1960825572 r0 (by decide +kernel)
  exact r1
private abbrev maps2 : List (Word × ℕ) :=
  [(7,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (31,0x9fe8fa97c878bf6af2b74a70deecead6cc68fe6ee2f64e601de0da15c0583d62d23542505ce4ca54c4487c66c2744640),
   (41,0x47e6f47725f86764fc57a7f006e2e43621e82660ec16a3e0c5eed4f52dd8e56cdcd5afd084eac4b429c8a468cc94abc0),
   (49,0x27e1720f43f807637a2fc1f066e5624e47e846676a6ec5e0a5e9528d4bd8856b5aadc9d0e4ed42cc4fc8c46f4aeccdc0)]
private theorem step2 : order h a2=4*order h a3 :=
  step 7 maps2 4 stable2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a4 := (2 : Word)::a3
private theorem stable3 : Stable h a3 0xd6144aa83734aa771572ac6a9319139f1bd5cf5365a8aa0e512f60d04db609a139c4e770171e75d9cf6cd2ab00d2c3758d2869d8dd2fc49d := by
  have r0 : Stable h a3 0x408000000000200000000000102000000000000000000002000600000000020008000040000000050000000100040018e000810004080 := initial (by decide +kernel)
  have r1 : Stable h a3 0xd6144aa83734aa771572ac6a9319139f1bd5cf5365a8aa0e512f60d04db609a139c4e770171e75d9cf6cd2ab00d2c3758d2869d8dd2fc49d := Green51ColumnGroup.refine 1992962857 r0 (by decide +kernel)
  exact r1
private theorem step3 : order h a3=order h a4 :=
  fixed 2 stable3 (by decide +kernel)

private abbrev a5 := (3 : Word)::a4
private theorem stable4 : Stable h a4 0xacfa17121410635e53ae33bc6fca848670cce32f9cfb8c81c845a0ddbe90831e6879a1e4f8ed2cfddaa241c6a465bdd2f72efcdc65c2a12f := by
  have r0 : Stable h a4 0x408000000000200000000000102000000000000000000002000600000000020008000040000000050000000100040018e000810108080 := initial (by decide +kernel)
  have r1 : Stable h a4 0xacfa17121410635e53ae33bc6fca848670cce32f9cfb8c81c845a0ddbe90831e6879a1e4f8ed2cfddaa241c6a465bdd2f72efcdc65c2a12f := Green51ColumnGroup.refine 1728058612 r0 (by decide +kernel)
  exact r1
private theorem step4 : order h a4=order h a5 :=
  fixed 3 stable4 (by decide +kernel)

private abbrev a6 := (11 : Word)::a5
private theorem stable5 : Stable h a5 0x8ecdba53f7cae9008d49762972de1421fc8da6f291a3a4f917202d2eca64ffd8ad62b538198c3e9ec10d849718e4f25cc9ad987d0ea1b390 := by
  have r0 : Stable h a5 0x408000000000200000000000102000000000000000000002000600000000020008000040000000050000000100040018e000818708080 := initial (by decide +kernel)
  have r1 : Stable h a5 0x8ecdba53f7cae9008d49762972de1421fc8da6f291a3a4f917202d2eca64ffd8ad62b538198c3e9ec10d849718e4f25cc9ad987d0ea1b390 := Green51ColumnGroup.refine 403581139 r0 (by decide +kernel)
  exact r1
private theorem step5 : order h a5=order h a6 :=
  fixed 11 stable5 (by decide +kernel)

theorem model08 : Nat.card (group (Green51NineteenColumns.multiplicity 8))=8 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model08
