import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 21 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 21
private abbrev a0 : List Word := []

private abbrev a1 := (1 : Word)::a0
private theorem stable0 : Stable h a0 0x1d832060c1810e0c1810e0408364c0183020c387641da030ac8281680c28502d00b20ac02856414187680c283060d903680c0b46815a3220 := by
  have r0 : Stable h a0 0x4080000000000000000000001020000000000010004000020000100000000200080020000100000010000000000400100000810004080 := initial (by decide +kernel)
  have r1 : Stable h a0 0x1d832060c1810e0c1810e0408364c0183020c387641da030ac8281680c28502d00b20ac02856414187680c283060d903680c0b46815a3220 := Green51ColumnGroup.refine 1993744286 r0 (by decide +kernel)
  exact r1
private abbrev maps0 : List (Word × ℕ) :=
  [(1,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (10,0xd3ec3adbccb8c7bd7fcf9dfdbe5ae1b67a63aa0ba4a22b2649859c41a51e5dd4d955f45b2433472c13c5306202384280),
   (20,0xabea3cbbab38c65ce7d61de3bfbb79affa7dd20da2c24ca631839a21c29e5c35414c744525d2df3593db486404582500),
   (25,0x9fe8fa97c878deecead6cc68bf6af2b74a70fe6ee2f64e601de0da15c0585ce4ca54c4483d62d23542507c66c2744640),
   (35,0xd175374b1c91f1f73f6b9e99bcc3ec26aa4a9c41e4062842d955b5433c13f9d7bd63be1bb4e36e2e8ac89461660e08c0),
   (40,0xfd76717f7e51e927346b2f14bc72613e7a41a823242a2b04ed37756f3f55f966307b6e10ac33652e3b45b862203a6a00),
   (48,0x9d70711f7851f0c6aa72ce8abdf2793ffa59d044a2524c829550f31758d3f8e6287aee08b5d2fb37dadbd864205a6c00),
   (61,0xa972b7331b11e876a7721f01bd23f2274a54fc27e2664e44b933b3235a15f837a3625e05ad62f6370b50ec66e6760f40)]
private theorem step0 : order h a0=8*order h a1 :=
  step 1 maps0 8 stable0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a2 := (2 : Word)::a1
private theorem stable1 : Stable h a1 0xf40dbc9ab46a92047a865ea86f88f314c6a93d83e0a40f7542ecd477105744c3e791c30a6e9ceb12e52d844f8636c50e0e8eef63e263e07e := by
  have r0 : Stable h a1 0x4080000000000000000000001020000000000010004000020000100000000200080020000100000010000000000400100000810006080 := initial (by decide +kernel)
  have r1 : Stable h a1 0xbbb97cb366ae1b366ae1ab57e72ddf2cd5b3842f20bdacdde407c76b376ed5ede3901dc040f2bb642f6b376cd9f9cbe76b354d1a03dba24 := Green51ColumnGroup.refine 1997523379 r0 (by decide +kernel)
  have r2 : Stable h a1 0xf40dbc9ab46a92047a865ea86f88f314c6a93d83e0a40f7542ecd477105744c3e791c30a6e9ceb12e52d844f8636c50e0e8eef63e263e07e := Green51ColumnGroup.refine 627246140 r1 (by decide +kernel)
  exact r2
private theorem step1 : order h a1=order h a2 :=
  fixed 2 stable1 (by decide +kernel)

private abbrev a3 := (24 : Word)::a2
private theorem stable2 : Stable h a2 0x516af207cf9d467cf9d4674c155eb4a9a3a7cf195e6589f38bc90e627d0a13a2e989aeb49125e84d19627d09f3e544d51768c274e59b826f := by
  have r0 : Stable h a2 0x408000000000000000000000102000000000001000400002000010000000020008002000010000001000000000040010000081010a080 := initial (by decide +kernel)
  have r1 : Stable h a2 0x516af207cf9d467cf9d4674c155eb4a9a3a7cf195e6589f38bc90e627d0a13a2e989aeb49125e84d19627d09f3e544d51768c274e59b826f := Green51ColumnGroup.refine 1965235019 r0 (by decide +kernel)
  exact r1
private theorem step2 : order h a2=order h a3 :=
  fixed 24 stable2 (by decide +kernel)

private abbrev a4 := (8 : Word)::a3
private theorem stable3 : Stable h a3 0x77101b361ab33861ab372cc38648fc30966d468a48293181606dd787d5b9a2c5cad897fcddb83dd5ca4c61bb53018a8673243942884eadeb := by
  have r0 : Stable h a3 0x40800000000000000000000010200000000000100040000200001000000002000d802000010000001000000000040010000081010a080 := initial (by decide +kernel)
  have r1 : Stable h a3 0x77101b361ab33861ab372cc38648fc30966d468a48293181606dd787d5b9a2c5cad897fcddb83dd5ca4c61bb53018a8673243942884eadeb := Green51ColumnGroup.refine 1452960207 r0 (by decide +kernel)
  exact r1
private theorem step3 : order h a3=order h a4 :=
  fixed 8 stable3 (by decide +kernel)

private abbrev a5 := (12 : Word)::a4
private theorem stable4 : Stable h a4 0xb9aa7d44fc36634e950f8d9df06e9657dec4a134233bc93809f628084bd15d78e5e0de9762c4f526cebd4fd12dbc15fc9df7dd62c9cca494 := by
  have r0 : Stable h a4 0x40800000000000000000000010200000000000100040000200001000000002000d802000010000001000000000040480000081010a080 := initial (by decide +kernel)
  have r1 : Stable h a4 0xb9aa7d44fc36634e950f8d9df06e9657dec4a134233bc93809f628084bd15d78e5e0de9762c4f526cebd4fd12dbc15fc9df7dd62c9cca494 := Green51ColumnGroup.refine 1323816400 r0 (by decide +kernel)
  exact r1
private theorem step4 : order h a4=order h a5 :=
  fixed 12 stable4 (by decide +kernel)

private abbrev a6 := (33 : Word)::a5
private theorem stable5 : Stable h a5 0x7d4c2c314dd98514a933f660c0d71d9bcc0543fdcadd6c50b24e997b54ec774b18d4c21cea3cb5d3371315d44ede67884df20eb6e5be4062 := by
  have r0 : Stable h a5 0x40800000000000000000000010200000000000100040000200001000000002000d802000010000001000004c00040480000081010a080 := initial (by decide +kernel)
  have r1 : Stable h a5 0x7d4c2c314dd98514a933f660c0d71d9bcc0543fdcadd6c50b24e997b54ec774b18d4c21cea3cb5d3371315d44ede67884df20eb6e5be4062 := Green51ColumnGroup.refine 1656447174 r0 (by decide +kernel)
  exact r1
private theorem step5 : order h a5=order h a6 :=
  fixed 33 stable5 (by decide +kernel)

theorem model21 : Nat.card (group (Green51NineteenColumns.multiplicity 21))=8 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model21
