import Green53SurjectiveColourMarginals

/-! # Least size of a selection meeting every marginal colour type -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green53ColourProducts

variable {ι I V : Type*}

def hits_types (tag : V → I) (Y : Set (ι → V)) : Prop := ∀ i j,∃ y∈Y, tag (y i)=j

theorem minimum_selection [Nonempty ι] [Fintype I] (tag : V → I) (onto : Function.Surjective tag) :
    (∀ Y : Finset (ι → V), hits_types tag (Y : Set (ι → V)) → Fintype.card I ≤ Y.card) ∧
    ∃ Y : Finset (ι → V), Y.card=Fintype.card I ∧ hits_types tag (Y : Set (ι → V)) := by
  classical
  let i : ι := Classical.arbitrary _
  constructor
  · intro Y all
    have sur : Function.Surjective (fun y : Y => tag (y.val i)) := by
      intro j
      obtain ⟨v,hv,eq'⟩ := all i j
      exact ⟨⟨v,hv⟩,eq'⟩
    simpa using Fintype.card_le_of_surjective _ sur
  · obtain ⟨s,hs⟩ := onto.hasRightInverse
    let e : I ↪ (ι → V) := ⟨fun j _ => s j,fun a b h => hs.injective (congrFun h i)⟩
    refine ⟨univ.map e,by simp,?_⟩
    intro k j
    exact ⟨e j,mem_map.mpr ⟨j,mem_univ _,rfl⟩,hs j⟩

end Green53ColourProducts

#print axioms Green53ColourProducts.hits_types
#print axioms Green53ColourProducts.minimum_selection
