import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 18 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 18
private abbrev a0 : List Word := []

private abbrev a1 := (32 : Word)::a0
private theorem stable0 : Stable h a0 0x1d93202c018302041830e1428568041830e14285680c08164c01836c0c285020c1830ac81b4061590168c9a0306140b2681c285640da3420 := by
  have r0 : Stable h a0 0x4080020000000000000000001000000000000010000001020000100000000000000020008000040010204000000008100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a0 0x1d93202c018302041830e1428568041830e14285680c08164c01836c0c285020c1830ac81b4061590168c9a0306140b2681c285640da3420 := Green51ColumnGroup.refine 1983027313 r0 (by decide +kernel)
  exact r1
private theorem step0 : order h a0=order h a1 :=
  fixed 32 stable0 (by decide +kernel)

private abbrev a2 := (4 : Word)::a1
private theorem stable1 : Stable h a1 0x1ff3e03f01c383101c60f1640586103038f162c8060e0c182f0306040e40803181c38bf81c08717f0186f804387160fe061e2c58218040b0 := by
  have r0 : Stable h a1 0x4080020000000000000000001000000000000010000001020006000000000000000020008000040010204000000008100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a1 0x1ff3e03f01c383101c60f1640586103038f162c8060e0c182f0306040e40803181c38bf81c08717f0186f804387160fe061e2c58218040b0 := Green51ColumnGroup.refine 1960633470 r0 (by decide +kernel)
  exact r1
private abbrev maps1 : List (Word × ℕ) :=
  [(4,0xffdfbcef9eb8bedbacae9aa8df5db4cf1cb09e59a48e18a07dd79c6d96983cd38c2c92885d55944d14901c51840c1080),
   (36,0x1d225c8f6b78bfa8742de150de2e6c4c67487ca444eeed609f2a7c0d63583da054afe9705c264cce6f68feac646ce540)]
private theorem step1 : order h a1=2*order h a2 :=
  step 4 maps1 2 stable1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a3 := (7 : Word)::a2
private theorem stable2 : Stable h a2 0x380811ffa50a1f868e39c4f2d3aa871d19c4e9e5aa287cfbcfb1e3cc472e59f8e8d1a70450314300882a0418a14304012a5660c128e18357 := by
  have r0 : Stable h a2 0x4080020000000000000000001000000000000010000001020006000000000000000020008000040010204000000008100000440004080 := initial (by decide +kernel)
  have r1 : Stable h a2 0x380811ffa50a1f868e39c4f2d3aa871d19c4e9e5aa287cfbcfb1e3cc472e59f8e8d1a70450314300882a0418a14304012a5660c128e18357 := Green51ColumnGroup.refine 1982968445 r0 (by decide +kernel)
  exact r1
private theorem step2 : order h a2=order h a3 :=
  fixed 7 stable2 (by decide +kernel)

private abbrev a4 := (59 : Word)::a3
private theorem stable3 : Stable h a3 0xd7efdc8eeddbf425e0f6bf88be25247bc6bf9f1125e1d3a3c9678f58f0891743de3c7c9f8e9e3cf3ef9d9f4f1e3cf7e79de2edd8a7000076 := by
  have r0 : Stable h a3 0x408002000000000000000000100000000000001000000102000600000000000000002000800004001020400000000818e000440004080 := initial (by decide +kernel)
  have r1 : Stable h a3 0xd7efdc8eeddbf425e0f6bf88be25247bc6bf9f1125e1d3a3c9678f58f0891743de3c7c9f8e9e3cf3ef9d9f4f1e3cf7e79de2edd8a7000076 := Green51ColumnGroup.refine 1130907151 r0 (by decide +kernel)
  exact r1
private theorem step3 : order h a3=order h a4 :=
  fixed 59 stable3 (by decide +kernel)

private abbrev a5 := (1 : Word)::a4
private theorem stable4 : Stable h a4 0xc81034d36ed90c0519882adcc46c0cca082a61bc6e24081e94d9b7922e9d10de50a159cc293009396749d4983008b2774917efcbd091225 := by
  have r0 : Stable h a4 0x4080f6000000000000000000100000000000001000000102000600000000000000002000800004001020400000000818e000440004080 := initial (by decide +kernel)
  have r1 : Stable h a4 0xc81034d36ed90c0519882adcc46c0cca082a61bc6e24081e94d9b7922e9d10de50a159cc293009396749d4983008b2774917efcbd091225 := Green51ColumnGroup.refine 1115961401 r0 (by decide +kernel)
  exact r1
private abbrev maps4 : List (Word × ℕ) :=
  [(1,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (2,0xffdfbcef9eb8bedbacae9aa8df5db4cf1cb09e59a48e18a07dd79c6d96983cd38c2c92885d55944d14901c51840c1080)]
private theorem step4 : order h a4=2*order h a5 :=
  step 1 maps4 2 stable4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a6 := (8 : Word)::a5
private theorem stable5 : Stable h a5 0x8e244cbb112d9de4848a8f455ca7e4450a8f4954a7c8758b66f3f193ecfdf9d98850fa7779fde70eed599f4e54a491a7edac5ae1ad835ef4 := by
  have r0 : Stable h a5 0x4080f6000000000000000000100000000000001000000102000600000000000000002000800004001020400000000818e000440006080 := initial (by decide +kernel)
  have r1 : Stable h a5 0x8e244cbb112d9de4848a8f455ca7e4450a8f4954a7c8758b66f3f193ecfdf9d98850fa7779fde70eed599f4e54a491a7edac5ae1ad835ef4 := Green51ColumnGroup.refine 1529022206 r0 (by decide +kernel)
  exact r1
private theorem step5 : order h a5=order h a6 :=
  fixed 8 stable5 (by decide +kernel)

theorem model18 : Nat.card (group (Green51NineteenColumns.multiplicity 18))=4 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model18
