import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 17 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 17
private abbrev a0 : List Word := []

private abbrev a1 := (60 : Word)::a0
private theorem stable0 : Stable h a0 0x142b47dc028506c01850a1418364c8283060c085680c18564041836c15903060c081060c1b20a15a036c059030e1c2b2681c18164c9a3420 := by
  have r0 : Stable h a0 0x80020000002000000000001020000000000010000001000000100040000000000000008000040010004000000008100000010204080 := initial (by decide +kernel)
  have r1 : Stable h a0 0x142b47dc028506c01850a1418364c8283060c085680c18564041836c15903060c081060c1b20a15a036c059030e1c2b2681c18164c9a3420 := Green51ColumnGroup.refine 1976631319 r0 (by decide +kernel)
  exact r1
private theorem step0 : order h a0=order h a1 :=
  fixed 60 stable0 (by decide +kernel)

private abbrev a2 := (1 : Word)::a1
private theorem stable1 : Stable h a1 0x448a1cd91c789e91b5122e27b6cc988b69edba5150dbb78ccd27b6d4e33369edba749edbb662245436d4d3336a64dc66504db74cc99421d6 := by
  have r0 : Stable h a1 0xfc020000002000000000001020000000000010000001000000100040000000000000008000040010004000000008100000010204080 := initial (by decide +kernel)
  have r1 : Stable h a1 0x448a1cd91c789e91b5122e27b6cc988b69edba5150dbb78ccd27b6d4e33369edba749edbb662245436d4d3336a64dc66504db74cc99421d6 := Green51ColumnGroup.refine 1997638179 r0 (by decide +kernel)
  exact r1
private abbrev maps1 : List (Word × ℕ) :=
  [(1,0xd74f7cefacf2df6ffee78c7055475c6da4d25d67de658450964b6caea8e29e6beea6886014434c2ca0c21c63ce248040),
   (61,0xa5407cdca7e2ec64ee95837027485c5eafc26e6cce178b50e4446c9da3f2ad60fed48760664c4c1fabd22f68de568f40)]
private theorem step1 : order h a1=2*order h a2 :=
  step 1 maps1 2 stable1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a3 := (2 : Word)::a2
private theorem stable2 : Stable h a2 0x326516a3f2e4153f1cc9990563a346722158900e2789125a380563ab968e2158902015891119c389e3ab868e21d3b2132a3b121a34cab816 := by
  have r0 : Stable h a2 0xfc020000002000000000001020000000000010000001000000100040000000000000008000040010004000000008100000010206080 := initial (by decide +kernel)
  have r1 : Stable h a2 0x326516a3f2e4153f1cc9990563a346722158900e2789125a380563ab968e2158902015891119c389e3ab868e21d3b2132a3b121a34cab816 := Green51ColumnGroup.refine 1985304788 r0 (by decide +kernel)
  exact r1
private abbrev maps2 : List (Word × ℕ) :=
  [(2,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (8,0xd74f7cefacf2df6ffee78c7055475c6da4d25d67de658450964b6caea8e29e6beea6886014434c2ca0c21c63ce248040)]
private theorem step2 : order h a2=2*order h a3 :=
  step 2 maps2 2 stable2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a4 := (7 : Word)::a3
private theorem stable3 : Stable h a3 0xae57c564b727264b62baa434ec2953965263b1b2ad3b2ae29334ec31b8a4ed33a64ca694754e5cb6ac5ea8a4edbb73b2685d2aa292945c7d := by
  have r0 : Stable h a3 0xfc02000000200000000000102000000000001000000100000010004000000000000000800004001000400000000810000001030a080 := initial (by decide +kernel)
  have r1 : Stable h a3 0xae57c564b727264b62baa434ec2953965263b1b2ad3b2ae29334ec31b8a4ed33a64ca694754e5cb6ac5ea8a4edbb73b2685d2aa292945c7d := Green51ColumnGroup.refine 1060086227 r0 (by decide +kernel)
  exact r1
private theorem step3 : order h a3=order h a4 :=
  fixed 7 stable3 (by decide +kernel)

private abbrev a5 := (8 : Word)::a4
private theorem stable4 : Stable h a4 0xf3661936a5b845d687cc981d50efdebb64579a17735bb12fe53d50874bf9e7578e14c5baf37ae5c910b71dbde7dfbc2a670d4b0ef66a1914 := by
  have r0 : Stable h a4 0xfc02000000200000000000102000000000001000000100000010004000000000000000800004001000400000000818e00001030a080 := initial (by decide +kernel)
  have r1 : Stable h a4 0xf3661936a5b845d687cc981d50efdebb64579a17735bb12fe53d50874bf9e7578e14c5baf37ae5c910b71dbde7dfbc2a670d4b0ef66a1914 := Green51ColumnGroup.refine 1481299453 r0 (by decide +kernel)
  exact r1
private theorem step4 : order h a4=order h a5 :=
  fixed 8 stable4 (by decide +kernel)

private abbrev a6 := (18 : Word)::a5
private theorem stable5 : Stable h a5 0x93a8eb8fc8522bea224f94ca4479f25502b8e70ad86e806642ea440919911298e78bab6a8bc952a60407a9e63cd9b063b13e1c279a7392e3 := by
  have r0 : Stable h a5 0xfc02000000200000000000102000000000001000000100000010004000000000000000800004001000400000000c88e00001030a080 := initial (by decide +kernel)
  have r1 : Stable h a5 0x93a8eb8fc8522bea224f94ca4479f25502b8e70ad86e806642ea440919911298e78bab6a8bc952a60407a9e63cd9b063b13e1c279a7392e3 := Green51ColumnGroup.refine 1808390911 r0 (by decide +kernel)
  exact r1
private theorem step5 : order h a5=order h a6 :=
  fixed 18 stable5 (by decide +kernel)

theorem model17 : Nat.card (group (Green51NineteenColumns.multiplicity 17))=4 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model17
