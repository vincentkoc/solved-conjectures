import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 20 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 20
private abbrev a0 : List Word := []

private abbrev a1 := (32 : Word)::a0
private theorem stable0 : Stable h a0 0xc0387791df7e8a1df700afa387641df7012c038764fa387641df7eecfa387791d830121d83e92c0387641d83e8afa38764c0387641d83020 := by
  have r0 : Stable h a0 0x200000000000000000800000001000008002000010000001000000100000000004080000400002000010004000000000102000010004080 := initial (by decide +kernel)
  have r1 : Stable h a0 0xc0387791df7e8a1df700afa387641df7012c038764fa387641df7eecfa387791d830121d83e92c0387641d83e8afa38764c0387641d83020 := Green51ColumnGroup.refine 1995656291 r0 (by decide +kernel)
  exact r1
private theorem step0 : order h a0=order h a1 :=
  fixed 32 stable0 (by decide +kernel)

private abbrev a2 := (28 : Word)::a1
private theorem stable1 : Stable h a1 0xaf1e28789933878982b84cf1e0378982c00af1e034cf1e03789935d4cf1e2878142c078153400af1e0378153384cf1e030af1e0378142a9 := by
  have r0 : Stable h a1 0x200000000000000000800000001000008002000010000001000006000000000004080000400002000010004000000000102000010004080 := initial (by decide +kernel)
  have r1 : Stable h a1 0xaf1e28789933878982b84cf1e0378982c00af1e034cf1e03789935d4cf1e2878142c078153400af1e0378153384cf1e030af1e0378142a9 := Green51ColumnGroup.refine 1988591664 r0 (by decide +kernel)
  exact r1
private abbrev maps1 : List (Word × ℕ) :=
  [(28,0x6660fc46e2f47621f856a3f02764ec07e6e43725e817a7e0e468dcc4ead4f429d8d4abd0a56ccc85eec4b52dc895afc0),
   (60,0x5a98dc1b9cccc8d1f889d5e87a1ad43b1ec4e853f0a957e0d890fc9994ec4ad9d80bddc8f812f4b916e46a5bd02b5fc0)]
private theorem step1 : order h a1=2*order h a2 :=
  step 28 maps1 2 stable1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a3 := (12 : Word)::a2
private theorem stable2 : Stable h a2 0xdc70e3639fbf193bfb719fc70eb239fb721dc70eb2fc70e323bfbf7dfc74ebd3bbb72139bbf21dc74e323bbbf19fc74e32dc74eb239bb712 := by
  have r0 : Stable h a2 0x2000000000000000008000000010000080020000100000010000060000005c0004080000400002000010004000000000102000010004080 := initial (by decide +kernel)
  have r1 : Stable h a2 0xdc70e3639fbf193bfb719fc70eb239fb721dc70eb2fc70e323bfbf7dfc74ebd3bbb72139bbf21dc74e323bbbf19fc74e32dc74eb239bb712 := Green51ColumnGroup.refine 1990541028 r0 (by decide +kernel)
  exact r1
private abbrev maps2 : List (Word × ℕ) :=
  [(12,0x6660fc46e2f47621f856a3f02764ec07e6e43725e817a7e0e468dcc4ead4f429d8d4abd0a56ccc85eec4b52dc895afc0),
   (52,0x6a50fca95ccc7a11f8b91dc8c8dad40bd6e4d89bd01b97e0e858dc2b54ecf819d83b15e84ad2f489dec45a93f0999fc0),
   (56,0x6af27ca9fe4c4a7074897c44f8bb583bb768d839501b3560e8fa5c2bf66cc878540b74647ab378b9bf485a3170993d40)]
private theorem step2 : order h a2=3*order h a3 :=
  step 12 maps2 3 stable2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a4 := (20 : Word)::a3
private theorem stable3 : Stable h a3 0x5dbf7b2df56478f95577891bfe28df5570a5dbfe2f91bf7aff95641991f3e0df885701de864015df37c9f88640091f37af5df3e2fde85738 := by
  have r0 : Stable h a3 0x2000000000000000008000000010000080020000100000010000060000005c000408000040000200001000404c000000102000010004080 := initial (by decide +kernel)
  have r1 : Stable h a3 0x5dbf7b2df56478f95577891bfe28df5570a5dbfe2f91bf7aff95641991f3e0df885701de864015df37c9f88640091f37af5df3e2fde85738 := Green51ColumnGroup.refine 1969708044 r0 (by decide +kernel)
  exact r1
private abbrev maps3 : List (Word × ℕ) :=
  [(20,0x4e627c5e23786ee0747ea1700f666c1f27682fe4643fa560cc6a5cdc2b58ece854fca9508d6e4c9d2f48adec44bdad40),
   (24,0x6660fc46e2f47621f856a3f02764ec07e6e43725e817a7e0e468dcc4ead4f429d8d4abd0a56ccc85eec4b52dc895afc0)]
private theorem step3 : order h a3=2*order h a4 :=
  step 20 maps3 2 stable3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a5 := (1 : Word)::a4
private theorem stable4 : Stable h a4 0x7270e38382f3e9da2cc8d8e73692382cc8872736d88e70e78da2f3ba8fb76f0dbd4c9b39d739e73b4e28dbd73b68fb4e0f73b76f839d4ca6 := by
  have r0 : Stable h a4 0x2000000000000000008000000010000080020000100000010000060000005c000408000040540200001000404c000000102000010004080 := initial (by decide +kernel)
  have r1 : Stable h a4 0x7270e38382f3e9da2cc8d8e73692382cc8872736d88e70e78da2f3ba8fb76f0dbd4c9b39d739e73b4e28dbd73b68fb4e0f73b76f839d4ca6 := Green51ColumnGroup.refine 1867409355 r0 (by decide +kernel)
  exact r1
private abbrev maps4 : List (Word × ℕ) :=
  [(1,0xaeaf7cbeee788e2d749e6c70efab6cffea68cf2964df68602ca75c3ce6580c25541c64506da34c7de2484d21445d6040),
   (25,0xfe697cee2878deeb74ceaa70bf6d6caf2c689fef648fae607c615c6c20585ce3544ca2503d654c2d24481de7440da640),
   (45,0x1ea47c0ee5783e26742e67705fa06c4fe1687f22646f63609cac5c8ced58bc2e54ac6f50dda84ccde948fd2a44ed6b40),
   (53,0x4e627c5e23786ee0747ea1700f666c1f27682fe4643fa560cc6a5cdc2b58ece854fca9508d6e4c9d2f48adec44bdad40)]
private theorem step4 : order h a4=4*order h a5 :=
  step 1 maps4 4 stable4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a6 := (2 : Word)::a5
private theorem stable5 : Stable h a5 0xc967754d6b41fd56f6b05c09f08fd6b604bc965aadc09f48d56f4fde601d514313559e53e337c342b3c73135115601e25234280b353e383b := by
  have r0 : Stable h a5 0x2000000000000000008000000010000080020000100000010000060000005c000408000040540200001000404c000000102000010006080 := initial (by decide +kernel)
  have r1 : Stable h a5 0x4775c1d6593ac6059afeb5af549d659aa40477538b5ace8e60585d9b4c0055d519aa63b1892105a8ea8d51ba10b4c0e8405ab50e3b183d8 := Green51ColumnGroup.refine 1638595030 r0 (by decide +kernel)
  have r2 : Stable h a5 0xc967754d6b41fd56f6b05c09f08fd6b604bc965aadc09f48d56f4fde601d514313559e53e337c342b3c73135115601e25234280b353e383b := Green51ColumnGroup.refine 1681464727 r1 (by decide +kernel)
  exact r2
private abbrev maps5 : List (Word × ℕ) :=
  [(2,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (22,0xaeaf7cbeee788e2d749e6c70efab6cffea68cf2964df68602ca75c3ce6580c25541c64506da34c7de2484d21445d6040)]
private theorem step5 : order h a5=2*order h a6 :=
  step 2 maps5 2 stable5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem model20 : Nat.card (group (Green51NineteenColumns.multiplicity 20))=96 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model20
