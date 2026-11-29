import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 11 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 11
private abbrev a0 : List Word := []

private abbrev a1 := (32 : Word)::a0
private theorem stable0 : Stable h a0 0x4080020000002000000000001020000100040000000080020000200000000000080000400000000010000000000000100000010004080 := by
  have r0 : Stable h a0 0x4080020000002000000000001020000100040000000080020000200000000000080000400000000010000000000000100000010004080 := initial (by decide +kernel)
  exact r0
private theorem step0 : order h a0=order h a1 :=
  fixed 32 stable0 (by decide +kernel)

private abbrev a2 := (1 : Word)::a1
private theorem stable1 : Stable h a1 0x702c5b816e3ca817e5c2870a142b16e1c0b702d47970a05f917e7cf551e7ca8f2a05b8f22d43850e1c2bf2a147951e5c0b50e3c8bf22c5b4 := by
  have r0 : Stable h a1 0x4080020000002000000000001020000100040000000080020006000000000000080000400000000010000000000000100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a1 0x702c5b816e3ca817e5c2870a142b16e1c0b702d47970a05f917e7cf551e7ca8f2a05b8f22d43850e1c2bf2a147951e5c0b50e3c8bf22c5b4 := Green51ColumnGroup.refine 1991807843 r0 (by decide +kernel)
  exact r1
private abbrev maps1 : List (Word × ℕ) :=
  [(1,0x619beef7c28b8e2515187c70209ffeb6c69bcf2105597860e393ce75caab0c2d359a7450a297de34cebb4d2925db7040),
   (2,0x516bedfbc1478e161a24bcb0106ffdbac557cf120a65b8a0d363cd79c9670c1e3aa6b4909267dd38cd774d1a2ae7b080),
   (4,0x496bebfba0c796161c24dd30086ffbbaa4d7d7120c65d920cb63cb79a8e7141e3ca6d5108a67db38acf7551a2ce7d100),
   (8,0x459be7f750cbaa251c18ee30049ff7b654dbeb210c59ea20c793c77558eb282d3c9ae6108697d7345cfb69292cdbe200),
   (22,0x484b3a9736cdbf944760e9b0094f2ad632ddfe905721eda0ca431a153eed3d9c67e2e1908b470a543afd7c9877a3e580),
   (25,0x448b35ab35cebf648b50da70058f25ea31defe609b11de60c68315293dee3d6cabd2d2508787056839fe7c68bb93d640),
   (35,0x9c467a22bd950a1f1fb4e4f0dd426a63b9854b1b0ff5e0e01e4e5aa0b5b588173f36ecd05f4a4ae1b1a5c9132f77e8c0),
   (37,0x9c267c22dd93121e9face570dd226c63d983531a8fede1601e2e5ca0d5b39016bf2eed505f2a4ce1d1a3d112af6fe940),
   (42,0xac15bc12ee53222d5f9cd6b0ed11ac53ea4363294fddd2a02e1d9c90e673a0257f1ede906f198cd1e263e1216f5fda80),
   (44,0xb415ba0aee55224cdf9cb730f511aa4bea456348cfddb320361d9a88e675a044ff1ebf1077198ac9e265e140ef5fbb00),
   (47,0xb810ad12ba07676d5acdc7f0f914bd53be1726694a8cc3e03a188d90b227e5657a4fcfd07b1c9dd1b637a4616a0ecbc0),
   (55,0xfc80b5133e4e076f0be8d1f0bd84a5523a5e466b1ba9d5e07e889591366e85672b6ad9d03f8c85d0327ec4633b2bddc0),
   (59,0xfc407a233d8d0b9f07d4e2f0bd446a62399d4a9b1795e6e07e485aa135ad89972756ead03f4c4ae031bdc8933717eec0),
   (61,0xfc207c235d8b139e87cce370bd246c62599b529a978de7607e285ca155ab9196a74eeb503f2c4ce051bbd092b70fef40),
   (62,0xfc10bc13ae47236d4bccd3b0bd14ac52aa5762695b8dd7a07e189c91a667a1656b4edb903f1c8cd0a277e0617b0fdf80)]
private theorem step1 : order h a1=15*order h a2 :=
  step 1 maps1 15 stable1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a3 := (49 : Word)::a2
private theorem stable2 : Stable h a2 0xf2ad5f957e66d4578b254c95349c57e7cabf2aea4dc9515e2578a31da9366d49b515f9c4aea64a993c9c9b52a4da937caba99312bc4aedb3 := by
  have r0 : Stable h a2 0x4080020000002000000000001020000100040000000080020006000000000000080000400000000010000000000000100000010006080 := initial (by decide +kernel)
  have r1 : Stable h a2 0xf2ad5f957e66d4578b254c95349c57e7cabf2aea4dc9515e2578a31da9366d49b515f9c4aea64a993c9c9b52a4da937caba99312bc4aedb3 := Green51ColumnGroup.refine 1996519514 r0 (by decide +kernel)
  exact r1
private theorem step2 : order h a2=order h a3 :=
  fixed 49 stable2 (by decide +kernel)

private abbrev a4 := (3 : Word)::a3
private theorem stable3 : Stable h a3 0x611a3308cc1ae38dfb363cd8feed8cc1846611b1b5cd8e37e8df824cc6d5ae36b8e330fd1b1e6c79aa9d6b8f1b5c6d5846c79bf46fd18370 := by
  have r0 : Stable h a3 0x4080020000002000000003881020000100040000000080020006000000000000080000400000000010000000000000100000010006080 := initial (by decide +kernel)
  have r1 : Stable h a3 0x611a3308cc1ae38dfb363cd8feed8cc1846611b1b5cd8e37e8df824cc6d5ae36b8e330fd1b1e6c79aa9d6b8f1b5c6d5846c79bf46fd18370 := Green51ColumnGroup.refine 1971015977 r0 (by decide +kernel)
  exact r1
private abbrev maps3 : List (Word × ℕ) :=
  [(3,0xffef7c20928b105187cf2c70beeb6c61969b5155978e28607de75ca29aab9259a74d24503ce34ce39ebbd35db70c2040),
   (5,0xffeefa20930d083187d74c70beeaea61971d4935979648607de6daa29b2d8a39a75544503ce2cae39f3dcb3db7144040),
   (23,0xf3daab6583ce0835159e6c70b2debb2487de493105df686071d28be78bee8a3d351c645030d69ba68ffecb39255d6040),
   (34,0x619efabee30d964187493c70209aeaffe71dd74597083860e396da3ceb2d1449a7cb3450a292ca7def3d554db78a3040),
   (36,0x619f7cbee28b8e2187515c70209b6cffe69bcf2597105860e3975c3ceaab0c29a7d35450a2934c7deebb4d2db7925040),
   (54,0x619beef7c28b8e2515187c70209ffeb6c69bcf2105597860e393ce75caab0c2d359a7450a297de34cebb4d2925db7040)]
private theorem step3 : order h a3=6*order h a4 :=
  step 3 maps3 6 stable3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a5 := (13 : Word)::a4
private theorem stable4 : Stable h a4 0x4299321ee863c3eeed6c3b65f4884c850a643de1c75b0fbbb58edfb8ed1e3f68f0fba177de1ad86b761a8fdbb47871d0f786b5df78a9f2cc := by
  have r0 : Stable h a4 0x4080020000002000000003881020000100040000000080020006000000000000080000400000000010000000000000100000018606080 := initial (by decide +kernel)
  have r1 : Stable h a4 0x4299321ee863c3eeed6c3b65f4884c850a643de1c75b0fbbb58edfb8ed1e3f68f0fba177de1ad86b761a8fdbb47871d0f786b5df78a9f2cc := Green51ColumnGroup.refine 1924399982 r0 (by decide +kernel)
  exact r1
private abbrev maps4 : List (Word × ℕ) :=
  [(13,0xffef7c20928b105187cf2c70beeb6c61969b5155978e28607de75ca29aab9259a74d24503ce34ce39ebbd35db70c2040),
   (14,0xf3dfbf6586da597515cf2c70b2dbaf2482ca1871058e286071d79fe78efadb7d354d245030d38fa68aea9a79250c2040),
   (28,0xbafb2d6586da105187cf2c70fbff3d2482ca5155978e286038f30de78efa9259a74d245079f71da68aead35db70c2040),
   (31,0xb6cbee20928b597515cf2c70f7cffe61969b1871058e286034c3cea29aabdb7d354d245075c7dee39ebb9a79250c2040)]
private theorem step4 : order h a4=4*order h a5 :=
  step 13 maps4 4 stable4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a6 := (20 : Word)::a5
private theorem stable5 : Stable h a5 0x800964149ab6254869ea58a8e67d05a93028091297ce9526986686c88fb0bc72e95240d2912e74af56db2e4550e4bb35244af4d24fcd6a5c := by
  have r0 : Stable h a5 0x4080020000002000000003881020000100040000000080020006000000000000080000400000000010002680000000100000018606080 := initial (by decide +kernel)
  have r1 : Stable h a5 0x800964149ab6254869ea58a8e67d05a93028091297ce9526986686c88fb0bc72e95240d2912e74af56db2e4550e4bb35244af4d24fcd6a5c := Green51ColumnGroup.refine 1182144073 r0 (by decide +kernel)
  exact r1
private abbrev maps5 : List (Word × ℕ) :=
  [(20,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (39,0xffef7c20928b105187cf2c70beeb6c61969b5155978e28607de75ca29aab9259a74d24503ce34ce39ebbd35db70c2040)]
private theorem step5 : order h a5=2*order h a6 :=
  step 20 maps5 2 stable5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem model11 : Nat.card (group (Green51NineteenColumns.multiplicity 11))=720 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model11
