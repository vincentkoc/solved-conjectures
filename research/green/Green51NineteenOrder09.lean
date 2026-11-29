import Green51ColumnCertificates
import Green51ColumnData

/-! # Binary column symmetries of nineteen-point frame model 9 -/

open Green51ColumnGroup
namespace Green51NineteenColumnOrders

set_option Elab.async false
set_option maxHeartbeats 3000000
private abbrev h := Green51NineteenColumns.multiplicity 9
private abbrev a0 : List Word := []

private abbrev a1 := (32 : Word)::a0
private theorem stable0 : Stable h a0 0x4080020000000000000000001000000000000000000080020000200000000000080020400000000010200001000400100000010004080 := by
  have r0 : Stable h a0 0x4080020000000000000000001000000000000000000080020000200000000000080020400000000010200001000400100000010004080 := initial (by decide +kernel)
  exact r0
private theorem step0 : order h a0=order h a1 :=
  fixed 32 stable0 (by decide +kernel)

private abbrev a2 := (8 : Word)::a1
private theorem stable1 : Stable h a1 0x8a70e453914f393c6a0c583162fc3ce609e827a29a8ae4e1e3878f7a7a8913d44f504940920bd82f5efc41260a08281ea47b251204481043 := by
  have r0 : Stable h a1 0x4080020000000000000000001000000000000000000080020006000000000000080020400000000010200001000400100000010004080 := initial (by decide +kernel)
  have r1 : Stable h a1 0x8a70e453914f393c6a0c583162fc3ce609e827a29a8ae4e1e3878f7a7a8913d44f504940920bd82f5efc41260a08281ea47b251204481043 := Green51ColumnGroup.refine 1984909362 r0 (by decide +kernel)
  exact r1
private abbrev maps1 : List (Word × ℕ) :=
  [(8,0x9fe8fa97c878bf6af2b74a70deecead6cc68fe6ee2f64e601de0da15c0583d62d23542505ce4ca54c4487c66c2744640),
   (22,0xcbe969f71aa6928cffae7f308aed79b61eb6d388efef7b2049e1497512861084df2c771008e5593416965180cf6d7300)]
private theorem step1 : order h a1=2*order h a2 :=
  step 8 maps1 2 stable1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a3 := (22 : Word)::a2
private theorem stable2 : Stable h a2 0x1376e89ba26c38b04a00980244b5b1f205881604e713f2ed8bb62c21786ae01b8070c8c3942810a05e35c23429f0a7de1c7836e1fb87f088 := by
  have r0 : Stable h a2 0x4080020000000000000000001000000000000000000080020006000000000000080020400000000010200001000404800000010004080 := initial (by decide +kernel)
  have r1 : Stable h a2 0x1376e89ba26c38b04a00980244b5b1f205881604e713f2ed8bb62c21786ae01b8070c8c3942810a05e35c23429f0a7de1c7836e1fb87f088 := Green51ColumnGroup.refine 1866433277 r0 (by decide +kernel)
  exact r1
private theorem step2 : order h a2=order h a3 :=
  fixed 22 stable2 (by decide +kernel)

private abbrev a4 := (6 : Word)::a3
private theorem stable3 : Stable h a3 0x2b2e595965573d5c857955e54a8d5c257ae5eb8aba2b4a5ae96b974982519566559ccd73a88d6235a08d72648a422920ad83899246491c9a := by
  have r0 : Stable h a3 0x4080020000000000000000001000000000000000000080020006000000000000080035800000000010200001000404800000010004080 := initial (by decide +kernel)
  have r1 : Stable h a3 0x2b2e595965573d5c857955e54a8d5c257ae5eb8aba2b4a5ae96b974982519566559ccd73a88d6235a08d72648a422920ad83899246491c9a := Green51ColumnGroup.refine 1910100352 r0 (by decide +kernel)
  exact r1
private theorem step3 : order h a3=order h a4 :=
  fixed 6 stable3 (by decide +kernel)

private abbrev a5 := (1 : Word)::a4
private theorem stable4 : Stable h a4 0xc3c9c617186676984f1e1c7870ab99571ccc733089c3e1c4c7132658f5c2804a013341cde6e84ba13d12cc72e98ba63d7bf4aa818a063302 := by
  have r0 : Stable h a4 0x4080020000000000000000001000000000000000000080020006000000000000080035800000000010200001000404801180010004080 := initial (by decide +kernel)
  have r1 : Stable h a4 0xc3c9c617186676984f1e1c7870ab99571ccc733089c3e1c4c7132658f5c2804a013341cde6e84ba13d12cc72e98ba63d7bf4aa818a063302 := Green51ColumnGroup.refine 1999621927 r0 (by decide +kernel)
  exact r1
private abbrev maps4 : List (Word × ℕ) :=
  [(1,0xffeefaf7ce78df6cf2d74c70beeaeab6ca689e68e29648607de6da75c6585d64d25544503ce2ca34c2481c60c2144040),
   (15,0xc7ef72ef4df8e76d7acfcff086eb62ae49e8a6696a8ecbe045e7526d45d865655a4dc7d004e3422c41c824614a0cc3c0),
   (23,0xa7e9728f4bf8876b7aafc9f0e6ed62ce4fe8c66f6aeecde025e1520d43d805635a2dc1d064e5424c47c844674a6cc5c0),
   (25,0x9fe8fa97c878bf6af2b74a70deecead6cc68fe6ee2f64e601de0da15c0583d62d23542505ce4ca54c4487c66c2744640)]
private theorem step4 : order h a4=4*order h a5 :=
  step 1 maps4 4 stable4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev a6 := (3 : Word)::a5
private theorem stable5 : Stable h a5 0x8f631c7c71d05140bc2e50b9639b41642a00a8329eca33182c608e6babd522948a5438104f0a9c2a5bce513e1d487508d0f4883540d516d2 := by
  have r0 : Stable h a5 0x4080020000000000000000001000000000000000000080020006000000000000080035800000000010200001000404801180010006080 := initial (by decide +kernel)
  have r1 : Stable h a5 0x8f631c7c71d05140bc2e50b9639b41642a00a8329eca33182c608e6babd522948a5438104f0a9c2a5bce513e1d487508d0f4883540d516d2 := Green51ColumnGroup.refine 24199490 r0 (by decide +kernel)
  exact r1
private abbrev maps5 : List (Word × ℕ) :=
  [(3,0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040),
   (5,0xffeefaf7ce78df6cf2d74c70beeaeab6ca689e68e29648607de6da75c6585d64d25544503ce2ca34c2481c60c2144040)]
private theorem step5 : order h a5=2*order h a6 :=
  step 3 maps5 2 stable5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem model09 : Nat.card (group (Green51NineteenColumns.multiplicity 9))=16 := by
  change Nat.card (group h)=_
  rw [←root,step0,step1,step2,step3,step4,step5,finish h (s:=a6) (by decide +kernel)]

end Green51NineteenColumnOrders
#print axioms Green51NineteenColumnOrders.model09
