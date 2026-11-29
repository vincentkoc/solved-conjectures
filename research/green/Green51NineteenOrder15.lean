import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 15 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 15
private abbrev a0 : List Word := []

private abbrev a1 := (1 : Word)::a0
private theorem stable0 : Stable h a0 0xd02b402c81850604185060c283640c283020418568c8185680c0836c0d9030a1418106141b2060d9036c0d9030a141b2681418168d1b3420 := by
  have r0 : Stable h a0 0x200080020000000000000000001000000000000010200001000000100040000000000000008000040010004000000008100000010204080 := initial (by decide +kernel)
  have r1 : Stable h a0 0xd02b402c81850604185060c283640c283020418568c8185680c0836c0d9030a1418106141b2060d9036c0d9030a141b2681418168d1b3420 := Green51ColumnGroup.refine 1998626589 r0 (by decide +kernel)
  exact r1
private abbrev maps0 : List (Word × ℕ) :=
  [(1,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (3,0xf7effc5565d465a6d8c72cf0b6ebec1461c424a2c88628e075e7dcd76df4e7aef84524d034e3cc9669e4a6aae80420c0),
   (4,0x20ca2c24da6ddf35d3db259261ce3c65de7d9e31c39a218228eaae2cfaefd71551d3051069eebe6dfeff961141920100),
   (8,0x10c92cef36d314d96deb269251cd3cae32c355dd7daa228218e9aee716511cf9efe3061059edbea612415dfdffa20200),
   (36,0xa0c22c571d51acf2ef5b2d92e1c63c161941edf6ff1a2982a8e2ae5f3dd3a4d26d530d10e9e6be1e39c3e5d67d120900),
   (40,0x90c12c9cf1ef671e516b2e92d1c53cddf5ff261a412a2a8298e1ae94d16d6f3ed3630e10d9e5bed5d57d2e3ac3220a00),
   (61,0xfe07c9da958ad6a543f23704ee46cdcad48ec6e447e27608de85c1fa1782f6274bd2b50ccec4c5ea5686e6664fc2f40),
   (63,0x7e0fc2762f417a1f83723f046e4ec6666e456a5e87627e085e8dca56ad495a9d8b52bd0c4eccce46ec4d4adc8f42fc0)]
private theorem step0 : order h a0=8*order h a1 :=
  step 1 maps0 8 stable0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a2 := (2 : Word)::a1
private theorem stable1 : Stable h a1 0xf31bcbeeb08d97265cd972e6e1752e6cb93265e379eb0a3792e4e17d85d4b9b365c997365fac285d617d85d4b9b365e3cb365df79973cec1 := by
  have r0 : Stable h a1 0x200080020000000000000000001000000000000010200001000000100040000000000000008000040010004000000008100000010206080 := initial (by decide +kernel)
  have r1 : Stable h a1 0xf31bcbeeb08d97265cd972e6e1752e6cb93265e379eb0a3792e4e17d85d4b9b365c997365fac285d617d85d4b9b365e3cb365df79973cec1 := Green51ColumnGroup.refine 1988697026 r0 (by decide +kernel)
  exact r1
private theorem step1 : order h a1=order h a2 :=
  fixed 2 stable1 (by decide +kernel)

private abbrev a3 := (8 : Word)::a2
private theorem stable2 : Stable h a2 0xe63f9876a2e7d6a55ad56ad3c5b5ad6ab52a52c7b96b164b9ad1c5bd16d6b4fb55a9569f59a8b17bc5f716d6b4f9f2d7b3b52c3b92722c44 := by
  have r0 : Stable h a2 0x20008002000000000000000000100000000000001020000100000010004000000000000000800004001000400000000810000001030a080 := initial (by decide +kernel)
  have r1 : Stable h a2 0xe63f9876a2e7d6a55ad56ad3c5b5ad6ab52a52c7b96b164b9ad1c5bd16d6b4fb55a9569f59a8b17bc5f716d6b4f9f2d7b3b52c3b92722c44 := Green51ColumnGroup.refine 1975688639 r0 (by decide +kernel)
  exact r1
private theorem step2 : order h a2=order h a3 :=
  fixed 8 stable2 (by decide +kernel)

private abbrev a4 := (6 : Word)::a3
private theorem stable3 : Stable h a3 0x7f15fbd3704c2747cd5f34e6209b4fdf9a3de5228a378729fe64208e826d398ee9f7a7309cdc182ee0c3826f9cb96ba07def1de9f09da4e0 := by
  have r0 : Stable h a3 0x20008002000000000000000000100000000000001020000100000010004000000000000000800004001000400000000c80000001030a080 := initial (by decide +kernel)
  have r1 : Stable h a3 0x7f15fbd3704c2747cd5f34e6209b4fdf9a3de5228a378729fe64208e826d398ee9f7a7309cdc182ee0c3826f9cb96ba07def1de9f09da4e0 := Green51ColumnGroup.refine 1821934308 r0 (by decide +kernel)
  exact r1
private theorem step3 : order h a3=order h a4 :=
  fixed 6 stable3 (by decide +kernel)

private abbrev a5 := (16 : Word)::a4
private theorem stable4 : Stable h a4 0x29dda6f81cd59b2edcfec362f9f536ef617d01fba8eabb3f9d88df2ce7d4d8be06f4651797abe7c439987dd360f1f11339c249d33e207102 := by
  have r0 : Stable h a4 0x20008002000000000000000000100000000000001020000100000010004000000000000000800004001000400000000c80118001030a080 := initial (by decide +kernel)
  have r1 : Stable h a4 0x29dda6f81cd59b2edcfec362f9f536ef617d01fba8eabb3f9d88df2ce7d4d8be06f4651797abe7c439987dd360f1f11339c249d33e207102 := Green51ColumnGroup.refine 1116584212 r0 (by decide +kernel)
  exact r1
private theorem step4 : order h a4=order h a5 :=
  fixed 16 stable4 (by decide +kernel)

private abbrev a6 := (34 : Word)::a5
private theorem stable5 : Stable h a5 0xc723143e634c4810883a18a4c178919d086c94e6ebde5ee20586b29305c6290c31b0d533af0f1e76db8ad5413367cc63f2b405cb6076a1f := by
  have r0 : Stable h a5 0x20008002000000000000000000100000000000001020000100000010004000000000000000800004050000400000000c80118001030a080 := initial (by decide +kernel)
  have r1 : Stable h a5 0xc723143e634c4810883a18a4c178919d086c94e6ebde5ee20586b29305c6290c31b0d533af0f1e76db8ad5413367cc63f2b405cb6076a1f := Green51ColumnGroup.refine 1152114792 r0 (by decide +kernel)
  exact r1
private theorem step5 : order h a5=order h a6 :=
  fixed 34 stable5 (by decide +kernel)

theorem model15 : Nat.card (group (Green51NineteenColumns.multiplicity 15))=8 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model15
