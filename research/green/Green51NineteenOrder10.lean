import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 10 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 10
private abbrev a0 : List Word := []

private abbrev a1 := (32 : Word)::a0
private theorem stable0 : Stable h a0 0x4000020008000000000000001020000000000000000000020000200000800000000020400000000010000001000400100000810004080 := by
  have r0 : Stable h a0 0x4000020008000000000000001020000000000000000000020000200000800000000020400000000010000001000400100000810004080 := initial (by decide +kernel)
  exact r0
private theorem step0 : order h a0=order h a1 :=
  fixed 32 stable0 (by decide +kernel)

private abbrev a2 := (16 : Word)::a1
private theorem stable1 : Stable h a1 0x6c6ebb636d8db6af5db366cd9b3c36d9b576d5db576cdabd7375eb9e6d5cdb6aedabb6366db366cd9b3caed9b1b6c6db1b6cd8d9bae6cde8 := by
  have r0 : Stable h a1 0x4000020008000000000000001020000000000000000000020006000000800000000020400000000010000001000400100000810004080 := initial (by decide +kernel)
  have r1 : Stable h a1 0x6c6ebb636d8db6af5db366cd9b3c36d9b576d5db576cdabd7375eb9e6d5cdb6aedabb6366db366cd9b3caed9b1b6c6db1b6cd8d9bae6cde8 := Green51ColumnGroup.refine 1985849722 r0 (by decide +kernel)
  exact r1
private abbrev maps1 : List (Word × ℕ) :=
  [(16,0xfc1dc913a332f43d4b1b83b0bd19d952a722b5395b5a87a07e15e991ab1276356b998b903f11f9d0af0237317bd88f80),
   (48,0xe84b1207f5e90fd56be06b902b4722c4f9d9ccd95b2367a06a433285fdc98ddd4b6263b0a94f0246f1f94ed17ba16f80)]
private theorem step1 : order h a1=2*order h a2 :=
  step 16 maps1 2 stable1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a3 := (1 : Word)::a2
private theorem stable2 : Stable h a2 0xd211a18086021868d0c18d260c7809a4c34d2d34b43061a3408d1a2b30d026969a5a6908134e931a74bb68634843010c04d3a42046810272 := by
  have r0 : Stable h a2 0x4000020008000000000000001020000000000000000000020006000000800000000020400000000500000001000400100000810004080 := initial (by decide +kernel)
  have r1 : Stable h a2 0xd211a18086021868d0c18d260c7809a4c34d2d34b43061a3408d1a2b30d026969a5a6908134e931a74bb68634843010c04d3a42046810272 := Green51ColumnGroup.refine 1982362041 r0 (by decide +kernel)
  exact r1
private abbrev maps2 : List (Word × ℕ) :=
  [(1,0xbafb2de78efa9259a7cf2c70fbff3da68aead35db78e286038f30d6586da1051874d245079f71d2482ca5155970c2040),
   (2,0x516df5bed30eaa824b453cb01069e5ffd71eeb865b0438a0d365d53cdb2e288a6bc734909261c57ddf3e698e7b863080),
   (4,0x1826df28e5d3961e3ca6dd305922cf69e1c3d71a2ce7d9209a2effaaedf314161c24d510db2aefebe9e355120c65d100),
   (5,0x1c2a2de7c5939212ce69fd705d2e3da6c183d316de28f9609e220d65cdb3101aeeebf550df261d24c9a3511efeaaf140),
   (8,0x3456d30495df8aad3cba6e307552c34591cfcba92cfb6a20b65ef3869dff08a51c386610f75ae3c799ef49a10c796200),
   (10,0x71665304b10e8a89edff5eb030624345b51ecb8dfdbe5aa0f36e7386b92e0881cd7d5690b26a63c7bd3e4985dd3c5280),
   (12,0x45daa6fb2149a244df1cbf3004deb6ba2559e340cf5dbb20c7d286792969204cff9eb71086d696382d796148efdfb300),
   (22,0x68c9328f574b8777c960e9b029cd22ce535bc673d921eda0eac1120d5f6b057fe9e2e190abc5024c5b7b447bf9a3e580),
   (23,0x54264e21f113da1eadafc9f015225e60f5039b1abdeecde0d62e6ea3f93358168d2dc1d0972a7ee2fd2319129d6cc5c0),
   (29,0x44ca35bf258bab74ce509b7005ce25fe219bea70de119f60c6c2153d2dab297ceed2935087c6057c29bb6878fe939740),
   (35,0xa4aa0b5f45b5b0fb4e4b14f0e5ae1b1e41a5f1ff5e0a10e026a22bdd4d9532f36ec91cd067a63b9c498573f77e8818c0),
   (47,0xb8190b5f8772b0398957a7f0f91d1b1e8362f13d9916a3e03a112bdd8f523231a9d5afd07b153b9c8b427335b994abc0),
   (57,0xccadce231335d8fc8b3742708da9de62172599f89b7646604ea5eea11b155af4abb54a500fa1fee01f051bf0bbf44e40),
   (59,0xfc4a1307a5ad899d4e7272f0bd4e0346a1bdc8995e3376e07e423385ad8d0b956ef07ad03f4623c4a99d4a917eb17ec0),
   (62,0xfc1dc913a332f43d4b1b83b0bd19d952a722b5395b5a87a07e15e991ab1276356b998b903f11f9d0af0237317bd88f80)]
private theorem step2 : order h a2=15*order h a3 :=
  step 1 maps2 15 stable2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a4 := (4 : Word)::a3
private theorem stable3 : Stable h a3 0x570dfea87f21fc7eff56a33abe4d86af53f32fccbfd5a9fbf876f630d4fe1ab7e65f99ab54c99d465cc87fa95c3f90fe433266ad5b70da71 := by
  have r0 : Stable h a3 0x4000020008000000000000001020000000000000000000020006000000800000000020400000000500000001000400100000810006080 := initial (by decide +kernel)
  have r1 : Stable h a3 0x570dfea87f21fc7eff56a33abe4d86af53f32fccbfd5a9fbf876f630d4fe1ab7e65f99ab54c99d465cc87fa95c3f90fe433266ad5b70da71 := Green51ColumnGroup.refine 1975782317 r0 (by decide +kernel)
  exact r1
private abbrev maps3 : List (Word × ℕ) :=
  [(4,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (5,0x34c3ce20928bdb7d35cf2c7075c7de61969b9a79258e2860b6cbeea29aab5975154d2450f7cffee39ebb1871050c2040),
   (22,0x71d79f28b2099649e6cf2c7030d38f69b619d74df68e2860f3dfbfaaba291441c64d2450b2dbafebbe395545d60c2040),
   (23,0xbafb2de78efa9259a7cf2c70fbff3da68aead35db78e286038f30d6586da1051874d245079f71d2482ca5155970c2040)]
private theorem step3 : order h a3=4*order h a4 :=
  step 4 maps3 4 stable3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a5 := (58 : Word)::a4
private theorem stable4 : Stable h a4 0xcec49ce63b58e10e1e75acd3b0cc63e6707e41f307b5383bc62685e59c1d8f90f989e6891331cb5c99ad0f6bc9fc2c709fcdcbe6b34c7632 := by
  have r0 : Stable h a4 0x4000020008000000000000001020000000000000000000020006000000800000000020400000000500000001000400100000c40006080 := initial (by decide +kernel)
  have r1 : Stable h a4 0xcec49ce63b58e10e1e75acd3b0cc63e6707e41f307b5383bc62685e59c1d8f90f989e6891331cb5c99ad0f6bc9fc2c709fcdcbe6b34c7632 := Green51ColumnGroup.refine 1892734878 r0 (by decide +kernel)
  exact r1
private theorem step4 : order h a4=order h a5 :=
  fixed 58 stable4 (by decide +kernel)

private abbrev a6 := (3 : Word)::a5
private theorem stable5 : Stable h a5 0xee222cec6598b7490270b121807e627c34055904a44f3926e62ebb6e9c9189f4807e098f1d2bf16ab9cc482cfd2013405212a9867e2c7a34 := by
  have r0 : Stable h a5 0x400003e808000000000000001020000000000000000000020006000000800000000020400000000500000001000400100000c40006080 := initial (by decide +kernel)
  have r1 : Stable h a5 0xee222cec6598b7490270b121807e627c34055904a44f3926e62ebb6e9c9189f4807e098f1d2bf16ab9cc482cfd2013405212a9867e2c7a34 := Green51ColumnGroup.refine 1429372962 r0 (by decide +kernel)
  exact r1
private theorem step5 : order h a5=order h a6 :=
  fixed 3 stable5 (by decide +kernel)

theorem model10 : Nat.card (group (Green51NineteenColumns.multiplicity 10))=120 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model10
