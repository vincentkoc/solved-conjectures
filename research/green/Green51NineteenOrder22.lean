import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 22 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 22
private abbrev a0 : List Word := []

private abbrev a1 := (15 : Word)::a0
private theorem stable0 : Stable h a0 0x258300ac8283060c1810a0418764d0183060c28764258320ec038368042877d15f7012c0285681408368fa283020da036804285641d93020 := by
  have r0 : Stable h a0 0x4080020000000000000000001020000000000010004080020000100000000000080020000100000010000000000400100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a0 0x258300ac8283060c1810a0418764d0183060c28764258320ec038368042877d15f7012c0285681408368fa283020da036804285641d93020 := Green51ColumnGroup.refine 1997095054 r0 (by decide +kernel)
  exact r1
private abbrev maps0 : List (Word × ℕ) :=
  [(15,0x9fe8fa97c878deecead6cc68bf6af2b74a70fe6ee2f64e601de0da15c0585ce4ca54c4483d62d23542507c66c2744640),
   (26,0x63e8c5c162eddd132a7f9902436acde1e0e5fd91225f1b0a4b4a4fe9c067f5b1a0573b886bc847c9426fd533a877b980),
   (28,0x63ef5ba0e36bdd14b41e188422eb4be1e77b9c10a45f1c9432aa4ff1a67f8c51a04f5d9073ae5fb0a26fcd55b00e5980)]
private theorem step0 : order h a0=3*order h a1 :=
  step 15 maps0 3 stable0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a2 := (7 : Word)::a1
private theorem stable1 : Stable h a1 0x52f5e8f823c58b162c3a10e752c1ae2c59d16852c152f60937a4c5d7323c983420dea97a847c51e1c5c5de84e873b145c5323d0c12705e85 := by
  have r0 : Stable h a1 0x4080020000000000000000001020000000000010004080020000100000000000080020000100000019e00000000400100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a1 0x52f5e8f823c58b162c3a10e752c1ae2c59d16852c152f60937a4c5d7323c983420dea97a847c51e1c5c5de84e873b145c5323d0c12705e85 := Green51ColumnGroup.refine 1987551564 r0 (by decide +kernel)
  exact r1
private abbrev maps1 : List (Word × ℕ) :=
  [(7,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (31,0x9fe8fa97c878deecead6cc68bf6af2b74a70fe6ee2f64e601de0da15c0585ce4ca54c4483d62d23542507c66c2744640)]
private theorem step1 : order h a1=2*order h a2 :=
  step 7 maps1 2 stable1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a3 := (5 : Word)::a2
private theorem stable2 : Stable h a2 0xd878f2544950c3430dfe47f83422a10e1e0879340094791293ca50f2b8965bbc8ecf6cf7923a64afe1847391f3fc09a1aa12961225288f70 := by
  have r0 : Stable h a2 0x4080020000000000000000001020000000000010004080020000100000000000080020000100000019e0000000040018e000010004080 := initial (by decide +kernel)
  have r1 : Stable h a2 0xd878f2544950c3430dfe47f83422a10e1e0879340094791293ca50f2b8965bbc8ecf6cf7923a64afe1847391f3fc09a1aa12961225288f70 := Green51ColumnGroup.refine 1978714944 r0 (by decide +kernel)
  exact r1
private theorem step2 : order h a2=order h a3 :=
  fixed 5 stable2 (by decide +kernel)

private abbrev a4 := (16 : Word)::a3
private theorem stable3 : Stable h a3 0xe11563292c97405c9de684793630f09e0644e0b637ef164b68ad970bc0c97b8d07d67067a223464f203b27a02a3c93d3fef2c8c496d1a2c3 := by
  have r0 : Stable h a3 0x4080020000000000000000001020000000000010004080020000100000000000080020000100000019e0000000040018e022810004080 := initial (by decide +kernel)
  have r1 : Stable h a3 0xe11563292c97405c9de684793630f09e0644e0b637ef164b68ad970bc0c97b8d07d67067a223464f203b27a02a3c93d3fef2c8c496d1a2c3 := Green51ColumnGroup.refine 244353387 r0 (by decide +kernel)
  exact r1
private theorem step3 : order h a3=order h a4 :=
  fixed 16 stable3 (by decide +kernel)

private abbrev a5 := (4 : Word)::a4
private theorem stable4 : Stable h a4 0xd9b6657e35e9aea63554112f62f3143573d1b6a2ba57b78dbdb6e9e4df5f883821666cbf043f7aea974bf3060657b506af495f995b60b6f4 := by
  have r0 : Stable h a4 0x4080020000000000000000001020000000000010004080020000100000000000080020000100000509e0000000040018e022810004080 := initial (by decide +kernel)
  have r1 : Stable h a4 0xd9b6657e35e9aea63554112f62f3143573d1b6a2ba57b78dbdb6e9e4df5f883821666cbf043f7aea974bf3060657b506af495f995b60b6f4 := Green51ColumnGroup.refine 1355345770 r0 (by decide +kernel)
  exact r1
private theorem step4 : order h a4=order h a5 :=
  fixed 4 stable4 (by decide +kernel)

private abbrev a6 := (32 : Word)::a5
private theorem stable5 : Stable h a5 0x4a8cc8f4e3448017d7d94e356ee243d4010e78eef7748d3914644496b83f932b3b4ceaad647311bec05c6653ee6f5b3ab04e3459f857739c := by
  have r0 : Stable h a5 0x4080020000000000000000001020000000000010004080020000100000000000080020000100000509e0000000040018e022c40004080 := initial (by decide +kernel)
  have r1 : Stable h a5 0x4a8cc8f4e3448017d7d94e356ee243d4010e78eef7748d3914644496b83f932b3b4ceaad647311bec05c6653ee6f5b3ab04e3459f857739c := Green51ColumnGroup.refine 260947341 r0 (by decide +kernel)
  exact r1
private theorem step5 : order h a5=order h a6 :=
  fixed 32 stable5 (by decide +kernel)

theorem model22 : Nat.card (group (Green51NineteenColumns.multiplicity 22))=6 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model22
