import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 19 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 19
private abbrev a0 : List Word := []

private abbrev a1 := (12 : Word)::a0
private theorem stable0 : Stable h a0 0x159077dc038306c0383061408368c03810a14085641408564fa3816c140837d0c1b00e0c1b00e15907680da321214085641408564d1a3220 := by
  have r0 : Stable h a0 0x4000020000002000000000001020000000000010000001000000100000000000080000008000040010004080000000100000010204080 := initial (by decide +kernel)
  have r1 : Stable h a0 0x159077dc038306c0383061408368c03810a14085641408564fa3816c140837d0c1b00e0c1b00e15907680da321214085641408564d1a3220 := Green51ColumnGroup.refine 1977544763 r0 (by decide +kernel)
  exact r1
private theorem step0 : order h a0=order h a1 :=
  fixed 12 stable0 (by decide +kernel)

private abbrev a2 := (15 : Word)::a1
private theorem stable1 : Stable h a1 0xcb234a31da70e11da70e1ca9f0cc89a6eafcb77292cb7729247a6ed0ca9f0a3c384769c384769cb234cc5658935cb77292cb772929858929 := by
  have r0 : Stable h a1 0x40000200000020000000000010200000000000100000010000001000000000000800000080000400100040cc000000100000010204080 := initial (by decide +kernel)
  have r1 : Stable h a1 0xcb234a31da70e11da70e1ca9f0cc89a6eafcb77292cb7729247a6ed0ca9f0a3c384769c384769cb234cc5658935cb77292cb772929858929 := Green51ColumnGroup.refine 1900402084 r0 (by decide +kernel)
  exact r1
private theorem step1 : order h a1=order h a2 :=
  fixed 15 stable1 (by decide +kernel)

private abbrev a3 := (32 : Word)::a2
private theorem stable2 : Stable h a2 0xa6b7098f586ccff586ccfba727b15586aa4a756efea756efe3186ab6a672798b33fd61b33fd61bab70b1f9e3a1aa756efea756efe87e3a4e := by
  have r0 : Stable h a2 0x4000020000002000000000001020000000000010000001000000100000000000080000008000040019e040cc000000100000010204080 := initial (by decide +kernel)
  have r1 : Stable h a2 0xa6b7098f586ccff586ccfba727b15586aa4a756efea756efe3186ab6a672798b33fd61b33fd61bab70b1f9e3a1aa756efea756efe87e3a4e := Green51ColumnGroup.refine 1847829183 r0 (by decide +kernel)
  exact r1
private theorem step2 : order h a2=order h a3 :=
  fixed 32 stable2 (by decide +kernel)

private abbrev a4 := (1 : Word)::a3
private theorem stable3 : Stable h a3 0x8988ac33a56bc03a56bc0224a031397e9ca88248eb88248eb1d7e9d2884a043af00e95af00e952388ab18362a5588248eb88248eb7562a71 := by
  have r0 : Stable h a3 0x4000020000002000000000001020000000000010000001000006000000000000080000008000040019e040cc000000100000010204080 := initial (by decide +kernel)
  have r1 : Stable h a3 0x8988ac33a56bc03a56bc0224a031397e9ca88248eb88248eb1d7e9d2884a043af00e95af00e952388ab18362a5588248eb88248eb7562a71 := Green51ColumnGroup.refine 1374920805 r0 (by decide +kernel)
  exact r1
private abbrev maps3 : List (Word × ℕ) :=
  [(1,0xffef7cdf6d74efae78cf2c70beeb6c9e6964aeaa688e28607de75c5d65546da6584d24503ce34c1c61442ca2480c2040),
   (13,0x7d245cdfae74ef6d784de750be286c1ca2442c61488eeb60ff2c7c5da6546d6558cfef703c204c9eaa64ae69680ce340)]
private theorem step3 : order h a3=2*order h a4 :=
  step 1 maps3 2 stable3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a5 := (49 : Word)::a4
private theorem stable4 : Stable h a4 0xbc8a475b6f82e4b6f82e48906d6a8e0c0bbd0f1d24d0f1d247a369b3d1072750b92dbe0b92dbe7489f6a2567586d0f1d24d0f1d2409f5cfe := by
  have r0 : Stable h a4 0x4000020000002000000000001020000000000010000001000006000000000000080000008000040019e040cc000000100000010206080 := initial (by decide +kernel)
  have r1 : Stable h a4 0xbc8a475b6f82e4b6f82e48906d6a8e0c0bbd0f1d24d0f1d247a369b3d1072750b92dbe0b92dbe7489f6a2567586d0f1d24d0f1d2409f5cfe := Green51ColumnGroup.refine 1508285906 r0 (by decide +kernel)
  exact r1
private theorem step4 : order h a4=order h a5 :=
  fixed 49 stable4 (by decide +kernel)

private abbrev a6 := (4 : Word)::a5
private theorem stable5 : Stable h a5 0xba1dfe6571f98e571f98e0c8025d2df2513256218a256218a395b0ce24807419c3a8479c3a847870b538f736f2825f61e425f61e423385a5 := by
  have r0 : Stable h a5 0x4000020000002000000003881020000000000010000001000006000000000000080000008000040019e040cc000000100000010206080 := initial (by decide +kernel)
  have r1 : Stable h a5 0xba1dfe6571f98e571f98e0c8025d2df2513256218a256218a395b0ce24807419c3a8479c3a847870b538f736f2825f61e425f61e423385a5 := Green51ColumnGroup.refine 489025752 r0 (by decide +kernel)
  exact r1
private abbrev maps5 : List (Word × ℕ) :=
  [(4,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (8,0xffef7cdf6d74efae78cf2c70beeb6c9e6964aeaa688e28607de75c5d65546da6584d24503ce34c1c61442ca2480c2040)]
private theorem step5 : order h a5=2*order h a6 :=
  step 4 maps5 2 stable5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem model19 : Nat.card (group (Green51NineteenColumns.multiplicity 19))=4 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model19
