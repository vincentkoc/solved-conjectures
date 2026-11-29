import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 14 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 14
private abbrev a0 : List Word := []

private abbrev a1 := (28 : Word)::a0
private theorem stable0 : Stable h a0 0xc828579c8285020428502042856404285020428564c828564c82856c1593212140810a140b20a159016c159010a140b26c140816c1593220 := by
  have r0 : Stable h a0 0x200000020000000000000000001000000000000010200001020000100040800000000000008000040010004000000008100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a0 0xc828579c8285020428502042856404285020428564c828564c82856c1593212140810a140b20a159016c159010a140b26c140816c1593220 := Green51ColumnGroup.refine 1952897726 r0 (by decide +kernel)
  exact r1
private theorem step0 : order h a0=order h a1 :=
  fixed 28 stable0 (by decide +kernel)

private abbrev a2 := (60 : Word)::a1
private theorem stable1 : Stable h a1 0xf1162d4f1162dc7b162dc7b162d97b162dc7b162d9f1162d9f1162e18be3c128af5ee48af7c648be1ee18be1ee48af7c618af5ee18be3c43 := by
  have r0 : Stable h a1 0x200000020000000000000000001000000000000010200001020000100040dc0000000000008000040010004000000008100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a1 0xf1162d4f1162dc7b162dc7b162d97b162dc7b162d9f1162d9f1162e18be3c128af5ee48af7c648be1ee18be1ee48af7c618af5ee18be3c43 := Green51ColumnGroup.refine 1994924325 r0 (by decide +kernel)
  exact r1
private theorem step1 : order h a1=order h a2 :=
  fixed 60 stable1 (by decide +kernel)

private abbrev a3 := (4 : Word)::a2
private theorem stable2 : Stable h a2 0xe17effde0204650022fe5017c462017c4650022fe2e020462e17efa2bfc3834be0006d100386d11c006a11c006d100386abe0006abfc3843 := by
  have r0 : Stable h a2 0x20007c020000000000000000001000000000000010200001020000100040dc0000000000008000040010004000000008100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a2 0xe17effde0204650022fe5017c462017c4650022fe2e020462e17efa2bfc3834be0006d100386d11c006a11c006d100386abe0006abfc3843 := Green51ColumnGroup.refine 1994513397 r0 (by decide +kernel)
  exact r1
private abbrev maps2 : List (Word × ℕ) :=
  [(4,0xfe18bcee59b8bf1cacaf5da8de9ab4cedbb09f9ea48fdfa07c109c6c51983d148c2d55885c92944cd3901d96840dd780),
   (8,0x7620fc56a2f46661f846e3f03724ec17a6e42765e807e7e0f428dcd4aad4e469d8c4ebd0b52ccc95aec4a56dc885efc0),
   (16,0x7a10fc3b14ec6a51f82b55e85a92f41b96e44ad3f00bd7e0f818dcb91ccce859d8a95dc8d89ad4999ec4c8dbd089dfc0)]
private theorem step2 : order h a2=3*order h a3 :=
  step 4 maps2 3 stable2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a4 := (8 : Word)::a3
private theorem stable3 : Stable h a3 0x603c7b961efddae7ec79ce63fdd6e63fd9ce7ec7d661efdd0603c7991ed9b1e1ea548df6a5b24f6d94def6d94a4f6a5b5e1ea54a51ed9b71 := by
  have r0 : Stable h a3 0x20007c020000000000000000001000000000000010200001020000100040dc0000000000008000040010004000000008100000440004080 := initial (by decide +kernel)
  have r1 : Stable h a3 0x603c7b961efddae7ec79ce63fdd6e63fd9ce7ec7d661efdd0603c7991ed9b1e1ea548df6a5b24f6d94def6d94a4f6a5b5e1ea54a51ed9b71 := Green51ColumnGroup.refine 1942627873 r0 (by decide +kernel)
  exact r1
private abbrev maps3 : List (Word × ℕ) :=
  [(8,0xfe287cee6978deaa74ceeb70bf2c6caf6d689fae648fef607c205c6c61585ca2544ce3503d244c2d65481da6440de740),
   (16,0xfe18bcee59b8bf1cacaf5da8de9ab4cedbb09f9ea48fdfa07c109c6c51983d148c2d55885c92944cd3901d96840dd780)]
private theorem step3 : order h a3=2*order h a4 :=
  step 8 maps3 2 stable3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a5 := (1 : Word)::a4
private theorem stable4 : Stable h a4 0x8eddbb18f4a95d4f49b9f4ede9194ede94e4f49b8a8f4a9718eddbfd6e0f9d56e00788a4039b9a40c7a1a40c7e1a4039a66e007b36e0f9c9 := by
  have r0 : Stable h a4 0x20007c020000000000000000001000000000000010200001020000100040dc000000000000800004001000400000000c800000440004080 := initial (by decide +kernel)
  have r1 : Stable h a4 0x8eddbb18f4a95d4f49b9f4ede9194ede94e4f49b8a8f4a9718eddbfd6e0f9d56e00788a4039b9a40c7a1a40c7e1a4039a66e007b36e0f9c9 := Green51ColumnGroup.refine 1854555874 r0 (by decide +kernel)
  exact r1
private abbrev maps4 : List (Word × ℕ) :=
  [(1,0x8e2f7c9e6e78aead74beec70cf2b6cdf6a68efa964ffe8600c275c1c66582ca5543ce4504d234c5d62486da1447de040),
   (9,0x9eed7c8eac78be6f74ae2e70dfe96ccfa868ff6b64ef2a601ce55c0ca4583c67542c26505de14c4da0487d63446d2240),
   (21,0xeeea7cfeab78ce6874de2970afee6cbfaf688f6c649f2d606ce25c7ca3584c60545c21502de64c3da7480d64441d2540),
   (29,0xfe287cee6978deaa74ceeb70bf2c6caf6d689fae648fef607c205c6c61585ca2544ce3503d244c2d65481da6440de740)]
private theorem step4 : order h a4=4*order h a5 :=
  step 1 maps4 4 stable4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a6 := (2 : Word)::a5
private theorem stable5 : Stable h a5 0xb56207965bb2b5370e7d65e90bc15e91c53370cd4965b93aab5606a5edc7396c520f526233a96944e074944dba96231f47c522d5bedc6e21 := by
  have r0 : Stable h a5 0x20007c020000000000000000001000000000000010200001020000100040dc000000000000800004001000400000000c800000440006080 := initial (by decide +kernel)
  have r1 : Stable h a5 0x3d456443d09cdb5ae640c5b221355b21ca55ae68d23d0a1543d468cda3fa5ee913286d7330e4585facbd85fa8117333ee091306d3a3fab95 := Green51ColumnGroup.refine 593280467 r0 (by decide +kernel)
  have r2 : Stable h a5 0xb56207965bb2b5370e7d65e90bc15e91c53370cd4965b93aab5606a5edc7396c520f526233a96944e074944dba96231f47c522d5bedc6e21 := Green51ColumnGroup.refine 699802244 r1 (by decide +kernel)
  exact r2
private abbrev maps5 : List (Word × ℕ) :=
  [(2,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (30,0x8e2f7c9e6e78aead74beec70cf2b6cdf6a68efa964ffe8600c275c1c66582ca5543ce4504d234c5d62486da1447de040)]
private theorem step5 : order h a5=2*order h a6 :=
  step 2 maps5 2 stable5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem model14 : Nat.card (group (Green51NineteenColumns.multiplicity 14))=48 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model14
