import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 16 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 16
private abbrev a0 : List Word := []

private abbrev a1 := (60 : Word)::a0
private theorem stable0 : Stable h a0 0xc28579c028502c0285020c28564c0285020c285640c28564c02856c1d9320a0c0810a0c0b2121d9016c0d901121c0b26c1c081640d93220 := by
  have r0 : Stable h a0 0x20000002000000000001020000000000010000001020000100040800000000000008000040010004000000008100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a0 0xc28579c028502c0285020c28564c0285020c285640c28564c02856c1d9320a0c0810a0c0b2121d9016c0d901121c0b26c1c081640d93220 := Green51ColumnGroup.refine 1975668264 r0 (by decide +kernel)
  exact r1
private theorem step0 : order h a0=order h a1 :=
  fixed 60 stable0 (by decide +kernel)

private abbrev a2 := (12 : Word)::a1
private theorem stable1 : Stable h a1 0xaa4c9ee3f66c8b3f6498baa4eca33e4ec8bab649a3ab66ca33e4c9ab2e8d193ab46893ab4519b2e8e8abaa8e89b2f451ab2f468a3aa8d1b0 := by
  have r0 : Stable h a1 0x7c020000002000000000001020000000000010000001020000100040800000000000008000040010004000000008100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a1 0xaa4c9ee3f66c8b3f6498baa4eca33e4ec8bab649a3ab66ca33e4c9ab2e8d193ab46893ab4519b2e8e8abaa8e89b2f451ab2f468a3aa8d1b0 := Green51ColumnGroup.refine 1987282936 r0 (by decide +kernel)
  exact r1
private abbrev maps1 : List (Word × ℕ) :=
  [(12,0xfe287cee6978deaa74ceeb70bf2c6caf6d689fae648fef607c205c6c61585ca2544ce3503d244c2d65481da6440de740),
   (20,0xfe18bcee59b8bf1cacaf5da8de9ab4cedbb09f9ea48fdfa07c109c6c51983d148c2d55885c92944cd3901d96840dd780)]
private theorem step1 : order h a1=2*order h a2 :=
  step 12 maps1 2 stable1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a3 := (8 : Word)::a2
private theorem stable2 : Stable h a2 0xe6ddbf153dfbaf53ddbafe6dfba652dfb8ae7ddbade7dfbad52ddbda76b6912e7be537e7be93f76b655ae6b655d77be93577be52de6b695b := by
  have r0 : Stable h a2 0x7c02000000200000000000102000000000001000000102000010004080000000000000800004001000404c000008100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a2 0xe6ddbf153dfbaf53ddbafe6dfba652dfb8ae7ddbade7dfbad52ddbda76b6912e7be537e7be93f76b655ae6b655d77be93577be52de6b695b := Green51ColumnGroup.refine 1967022680 r0 (by decide +kernel)
  exact r1
private theorem step2 : order h a2=order h a3 :=
  fixed 8 stable2 (by decide +kernel)

private abbrev a4 := (16 : Word)::a3
private theorem stable3 : Stable h a3 0x67e7c8bf993244f993c9167e7269f9e721d6793cd36793201f9e7c9afa04952c0bdaccc0bc902fa05ab0c005af4fabc96cfabdadfc004919 := by
  have r0 : Stable h a3 0x7c02000000200000000000102000000000001000000102000010004080000000000000800004001000404c00000c800000010004080 := initial (by decide +kernel)
  have r1 : Stable h a3 0x67e7c8bf993244f993c9167e7269f9e721d6793cd36793201f9e7c9afa04952c0bdaccc0bc902fa05ab0c005af4fabc96cfabdadfc004919 := Green51ColumnGroup.refine 1752751280 r0 (by decide +kernel)
  exact r1
private theorem step3 : order h a3=order h a4 :=
  fixed 16 stable3 (by decide +kernel)

private abbrev a5 := (1 : Word)::a4
private theorem stable4 : Stable h a4 0xa29d38bca60c5cca613d6a29cc59ca9cc4fa2613e1a260c69ca9d3b856bf57a28231f6282357456bf1a128bf1de562355556231b228bf542 := by
  have r0 : Stable h a4 0x7c02000000200000000000102000000000001000000102000010004080000000000000800004050000404c00000c800000010004080 := initial (by decide +kernel)
  have r1 : Stable h a4 0xa29d38bca60c5cca613d6a29cc59ca9cc4fa2613e1a260c69ca9d3b856bf57a28231f6282357456bf1a128bf1de562355556231b228bf542 := Green51ColumnGroup.refine 1789547244 r0 (by decide +kernel)
  exact r1
private abbrev maps4 : List (Word × ℕ) :=
  [(1,0xcf2f7cdf6e78efad74ffec708e2b6c9e6a68aea964bee8604d275c5d66586da5547de4500c234c1c62482ca1443ce040),
   (9,0xae2d7cbe6c788eaf749eee70ef296cff6868cfab64dfea602c255c3c64580ca7541ce6506d214c7d60484da3445de240),
   (21,0x9f2a7c8f6b78bfa874afe970de2e6cce6f68feac64eeed601d225c0d63583da0542de1505c264c4c67487ca4446ce540),
   (29,0xfe287cee6978deaa74ceeb70bf2c6caf6d689fae648fef607c205c6c61585ca2544ce3503d244c2d65481da6440de740)]
private theorem step4 : order h a4=4*order h a5 :=
  step 1 maps4 4 stable4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a6 := (3 : Word)::a5
private theorem stable5 : Stable h a5 0xb9f0be1aa36192aa37e2db9f06c7ab1a1a9b90e30ab90c6d9ab1a37095cfdc07faf1a57fafdbb95cd8ae13cf4d303ae26c03aed4213cd81d := by
  have r0 : Stable h a5 0x7c02000000200000000000102000000000001000000102000010004080000000000000800004050000404c00000c800000010006080 := initial (by decide +kernel)
  have r1 : Stable h a5 0xb9f0be1aa36192aa37e2db9f06c7ab1a1a9b90e30ab90c6d9ab1a37095cfdc07faf1a57fafdbb95cd8ae13cf4d303ae26c03aed4213cd81d := Green51ColumnGroup.refine 1308732034 r0 (by decide +kernel)
  exact r1
private abbrev maps5 : List (Word × ℕ) :=
  [(3,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (15,0xcf2f7cdf6e78efad74ffec708e2b6c9e6a68aea964bee8604d275c5d66586da5547de4500c234c1c62482ca1443ce040)]
private theorem step5 : order h a5=2*order h a6 :=
  step 3 maps5 2 stable5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem model16 : Nat.card (group (Green51NineteenColumns.multiplicity 16))=16 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model16
