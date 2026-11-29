import Green51SixteenAffineOrbits
import Green51SixteenExtensionMasks

/-! # Classifying insertions by the new ten- and twelve-point zero sums -/

open Finset Green50Downsets Green51SixteenSites Green51PerfectColumns Green51SixteenPhysical
open Green51SixteenCases Green51SixteenOrbits Green51TenDimensions Green51FourSpace
open Green51FrameObstructions Green51ExtensionBits
open scoped Classical
namespace Green51CompletionNumbers
local notation "V" => Cube 11

theorem relation_insert_iff {A : Finset V} {x : V} (fresh : x∉A) (j : ℕ) :
    (subsets (insert x A) (j+1)).Nonempty ↔ (subsets A (j+1)).Nonempty ∨ x∈sums A j := by
  constructor
  · rintro ⟨T,hT⟩
    obtain ⟨hs,z⟩ := mem_filter.mp hT
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp hs
    by_cases hx : x∈T
    · right
      let U := T.erase x
      have incl : U⊆A := fun y hy => (mem_insert.mp (inc (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
      have c : U.card=j := by change (T.erase x).card=j; rw [card_erase_of_mem hx,sz]; omega
      have su := T.add_sum_erase id hx
      change x+syndrome U=syndrome T at su
      have eq := add_left_cancel ((su.trans z).trans (ZModModule.add_self x).symm)
      exact mem_image.mpr ⟨U,mem_powersetCard.mpr ⟨incl,c⟩,eq⟩
    · left
      have sub : T⊆A := fun y hy => (mem_insert.mp (inc hy)).resolve_left (fun eq => hx (eq ▸ hy))
      exact ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,sz⟩,z⟩⟩
  · rintro (⟨T,hT⟩|hx)
    · obtain ⟨inc,z⟩ := mem_filter.mp hT
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp inc
      exact ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans (subset_insert _ _),sz⟩,z⟩⟩
    · obtain ⟨T,sel,eq⟩ := mem_image.mp hx
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp sel
      have out : x∉T := fun h => fresh (sub h)
      refine ⟨insert x T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_insert x sub,?_⟩,?_⟩⟩
      · rw [card_insert_of_notMem out,sz]
      · change (∑y∈insert x T,y)=0
        rw [sum_insert out,←eq]
        exact ZModModule.add_self _

noncomputable def degreeAfter (A : Finset V) (x : V) : ℕ :=
  if (subsets (insert x A) 10).Nonempty then 0
  else if (subsets (insert x A) 12).Nonempty then 32 else 28

theorem degreeAfter_eq {A : Finset V} (n : A.card=15) {x : V} (hx : x∈extensions A) :
    degreeAfter A x=(extensions (insert x A)).card := by
  obtain ⟨out,safe⟩ := (mem_filter.mp hx).2
  have size : (insert x A).card=16 := by rw [card_insert_of_notMem out,n]
  have transport {B : Finset V} (copy : AffineCopy B (insert x A)) (j : ℕ) (even : 2∣j) :
      (subsets (insert x A) j).card=(subsets B j).card := by
    obtain ⟨g,t,eq⟩ := copy;rw [←eq];exact affine_subset_count B g t j even
  rcases Green51SixteenOrbits.classification size safe with ⟨copy,c⟩|⟨copy,c⟩|⟨copy,c⟩
  · have t := (transport copy 10 (by decide)).trans first_type.2.2.1
    have d := (transport copy 12 (by decide)).trans first_type.2.2.2
    simp [degreeAfter,←Finset.card_pos,t,d,c]
  · have t := (transport copy 10 (by decide)).trans second_type.2.2.1
    have d := (transport copy 12 (by decide)).trans second_type.2.2.2
    simp [degreeAfter,←Finset.card_pos,t,d,c]
  · have t := (transport copy 10 (by decide)).trans third_type.2.2.1
    simp [degreeAfter,←Finset.card_pos,t,c]

end Green51CompletionNumbers
#print axioms Green51CompletionNumbers.relation_insert_iff
#print axioms Green51CompletionNumbers.degreeAfter_eq
