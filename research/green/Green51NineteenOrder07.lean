import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 7 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 7
private abbrev a0 : List Word := []

private abbrev a1 := (16 : Word)::a0
private theorem stable0 : Stable h a0 0x4000000008002000000000000020000000040000000080000000200000800200000000400000000020000001000000100000010204080 := by
  have r0 : Stable h a0 0x4000000008002000000000000020000000040000000080000000200000800200000000400000000020000001000000100000010204080 := initial (by decide +kernel)
  exact r0
private abbrev maps0 : List (Word × ℕ) :=
  [(16,0xfc191a89ce472364ed56b3b0bd1d0ac8ca576260fd17b7a07e113a0bc667a16ccdd4bb903f152a4ac277e068dd95bf80),
   (32,0xf436264acdc913a85fad53b0763e06c8c5e991a07f2f5b90b532360bc9d952ac4fec57a0373a1689c1f9d0a46f6e5f80)]
private theorem step0 : order h a0=2*order h a1 :=
  step 16 maps0 2 stable0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a2 := (32 : Word)::a1
private theorem stable1 : Stable h a1 0x4000000008002000000000000020000000040000000080000000200000800200000000400000000500000001000000100000010204080 := by
  have r0 : Stable h a1 0x4000000008002000000000000020000000040000000080000000200000800200000000400000000500000001000000100000010204080 := initial (by decide +kernel)
  exact r0
private theorem step1 : order h a1=order h a2 :=
  fixed 32 stable1 (by decide +kernel)

private abbrev a3 := (1 : Word)::a2
private theorem stable2 : Stable h a2 0x4000000008002000000000000020000000040000000080000006000000800200000000400000000500000001000000100000010204080 := by
  have r0 : Stable h a2 0x4000000008002000000000000020000000040000000080000006000000800200000000400000000500000001000000100000010204080 := initial (by decide +kernel)
  exact r0
private abbrev maps2 : List (Word × ℕ) :=
  [(1,0xbafb2d6586da105187cf2c70fbff3d2482ca5155978e286038f30de78efa9259a74d245079f71da68aead35db70c2040),
   (2,0x9e592679c75f20a2c9c73cb0df5d3638c34f61a6d98638a01c5106fbcf7fa2aae94534905d5516bacb6fe3aef9043080),
   (3,0xa6aa2b5d459530f34ecb1cf0e7ae3b1c418571f75e8a18e024a20bdf4db5b2fb6e4914d065a61b9e49a5f3ff7e0810c0),
   (4,0xbaa8a65d36df045349e3cd30fbacb61c32cf455759a2c92038a086df3eff865b6961c51079a4969e3aefc75f7920c100),
   (8,0x9ef8eb65175508a18ef34e30dffcfb24134549a59eb24a201cf0cbe71f758aa9ae7146105df4dba61b65cbadbe304200),
   (12,0xa6586d79259a0cf2c7d38f30e75c7d38218a4df6d7928b2024504dfb2dba8efae751871065545dba29aacffef7108300),
   (22,0x484f6bb3a0d5de160e25f9b0094b7bf2a4c59f121e64fda0ca474b31a8f55c1e2ea7f1908b435b70ace51d1a3ee6f580),
   (27,0x603f6687a11fdec489395af0213b76c6a50f9fc099785ee0e2374605a93f5ccca9bb52d0a3335644ad2f1dc8b9fa56c0),
   (29,0x701dab8bf215e644ce1dab703119bbcaf605a740de5caf60f2158b09fa35644cee9fa350b3119b48fe252548fedea740),
   (37,0x4b7b09f580e6121e9face5700a7f19b484f6531a8fede160c973297788c69016bf2eed50887739368cd6d112af6fe940),
   (42,0x53e8c9ed13260a8d5fb476b012ecd9ac17364b894ff572a0d1e0e96f1b0688857f367e9090e4f92e1f16c9816f777a80),
   (47,0x47ea07ed40ad323d5a9897f006ee17ac44bd73394ad993e0c5e2276f488db0357a1a9fd084e6372e4c9df1316a5b9bc0),
   (55,0xfc8895913e4e07672b6ad1f0bd8c85d03a5e46633b2bd5e07e80b513366e856f0be8d9d03f84a552327ec46b1ba9ddc0),
   (57,0xd4c8daa11f870bb52d7e627095cccae01b974ab13d3f666056c0fa2317a789bd0dfc6a5017c4ea6213b7c8b91dbd6e40),
   (62,0xfc191a89ce472364ed56b3b0bd1d0ac8ca576260fd17b7a07e113a0bc667a16ccdd4bb903f152a4ac277e068dd95bf80)]
private theorem step2 : order h a2=15*order h a3 :=
  step 1 maps2 15 stable2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a4 := (5 : Word)::a3
private theorem stable3 : Stable h a3 0xadd0d84209bd76e90158b162c7d6e16c21aedc1210561ba44284610b085b856f5d08248dec020409c4343602b70486bb7b00923774eb09b := by
  have r0 : Stable h a3 0x4000000008002000000000000020000000040000000080000006000000800200000000400000000500000001000000100000010206080 := initial (by decide +kernel)
  have r1 : Stable h a3 0xadd0d84209bd76e90158b162c7d6e16c21aedc1210561ba44284610b085b856f5d08248dec020409c4343602b70486bb7b00923774eb09b := Green51ColumnGroup.refine 1880343462 r0 (by decide +kernel)
  exact r1
private abbrev maps3 : List (Word × ℕ) :=
  [(5,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (23,0x71d79f28b2099649e6cf2c7030d38f69b619d74df68e2860f3dfbfaaba291441c64d2450b2dbafebbe395545d60c2040),
   (36,0x34c3cea29aab597515cf2c7075c7dee39ebb1871058e2860b6cbee20928bdb7d354d2450f7cffe61969b9a79250c2040),
   (54,0xbafb2d6586da105187cf2c70fbff3d2482ca5155978e286038f30de78efa9259a74d245079f71da68aead35db70c2040)]
private theorem step3 : order h a3=4*order h a4 :=
  step 5 maps3 4 stable3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a5 := (9 : Word)::a4
private theorem stable4 : Stable h a4 0x89d5f5605b7ae6ea4b6902158869731083ecce76beda413127cf96f2200bac4eb99f3425d46ed69b42a77c40475daf9575acd1bba93269ac := by
  have r0 : Stable h a4 0x4000000008002000000000000020000000040000000080000006000000800200000000400000000500000001000000100022810206080 := initial (by decide +kernel)
  have r1 : Stable h a4 0x89d5f5605b7ae6ea4b6902158869731083ecce76beda413127cf96f2200bac4eb99f3425d46ed69b42a77c40475daf9575acd1bba93269ac := Green51ColumnGroup.refine 1898052335 r0 (by decide +kernel)
  exact r1
private theorem step4 : order h a4=order h a5 :=
  fixed 9 stable4 (by decide +kernel)

private abbrev a6 := (2 : Word)::a5
private theorem stable5 : Stable h a5 0x9057cd0a34af5504fcaec788b4ba47e860d5afcc7c4b53e1c3bc35bfc850a07533e00a415f1e8344dc00170b2b7c377afd0c475d88c9372f := by
  have r0 : Stable h a5 0x4000000008002000000000000020000000040000000080000006000000800200000000400000000500000001000248100022810206080 := initial (by decide +kernel)
  have r1 : Stable h a5 0x6677cd5f96139f3b52c52a55695154ce96f3eaad79b1208d4dfe6e8b91f13b34e7dddba89f05cb77028cf349600b9be61bab6fad3040b9ed := Green51ColumnGroup.refine 1878614494 r0 (by decide +kernel)
  have r2 : Stable h a5 0x9057cd0a34af5504fcaec788b4ba47e860d5afcc7c4b53e1c3bc35bfc850a07533e00a415f1e8344dc00170b2b7c377afd0c475d88c9372f := Green51ColumnGroup.refine 1777268931 r1 (by decide +kernel)
  exact r2
private theorem step5 : order h a5=order h a6 :=
  fixed 2 stable5 (by decide +kernel)

theorem model07 : Nat.card (group (Green51NineteenColumns.multiplicity 7))=120 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model07
