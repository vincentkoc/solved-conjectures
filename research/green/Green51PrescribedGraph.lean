import Green51FaithfulSumLifts

/-! # Lifting binary labels with prescribed marks -/

open Finset Module
open scoped Classical Pointwise
namespace Green51QuotientLifts
local notation "F" => ZMod 2
variable {G H : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]
  [AddCommGroup H] [Module F H] [DecidableEq H]

/-- Marking the elements of a three-flat-avoiding family by an arbitrary finite
set preserves its size and the affine cap in the double. -/
theorem prescribed_marks (A : Finset G) (B : Finset H) (non : B.Nonempty)
    (fits : B.card ≤ A.card)
    (avoid : ∀ (W : Submodule F G) (x : G), x +ᵥ (W:Set G) ⊆ ↑(A+A) → finrank F W ≤ 2) :
    ∃ C : Finset (G×H), C.card=A.card ∧ C.image Prod.fst=A ∧ C.image Prod.snd=B ∧
      ∀ (W : Submodule F (G×H)) (x : G×H), x +ᵥ (W:Set (G×H)) ⊆ ↑(C+C) →
        finrank F W ≤ 2 := by
  haveI : Nonempty (↥B) := by obtain ⟨b,hb⟩ := non; exact ⟨⟨b,hb⟩⟩
  obtain ⟨e⟩ : Nonempty (↥B ↪ ↥A) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using fits)
  let g := Function.invFun e
  have onto : Function.Surjective g := (Function.leftInverse_invFun e.injective).surjective
  let f (a : ↥A) : G×H := (a.val,(g a).val)
  let C := univ.image f
  have inj : Function.Injective f := fun a b eq => Subtype.ext (congrArg Prod.fst eq)
  have card : C.card=A.card := by simp [C,card_image_of_injective _ inj]
  have first : C.image Prod.fst=A := by
    ext x; constructor
    · intro h
      obtain ⟨_,hc,rfl⟩ := mem_image.mp h
      obtain ⟨a,_,rfl⟩ := mem_image.mp hc
      exact a.property
    · intro h
      exact mem_image.mpr ⟨f ⟨x,h⟩,mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩,rfl⟩
  have second : C.image Prod.snd=B := by
    ext y; constructor
    · intro h
      obtain ⟨_,hc,rfl⟩ := mem_image.mp h
      obtain ⟨a,_,rfl⟩ := mem_image.mp hc
      exact (g a).property
    · intro h
      obtain ⟨a,ha⟩ := onto ⟨y,h⟩
      exact mem_image.mpr ⟨f a,mem_image.mpr ⟨a,mem_univ _,rfl⟩,congrArg Subtype.val ha⟩
  refine ⟨C,card,first,second,?_⟩
  apply lifts_avoid C (LinearMap.fst F G H)
  · exact (congrArg Finset.card first).trans card.symm
  · change ∀ (W : Submodule F G) (x : G), x +ᵥ (W:Set G) ⊆ ↑(C.image Prod.fst+C.image Prod.fst) →
      finrank F W ≤ 2
    rwa [first]

end Green51QuotientLifts

#print axioms Green51QuotientLifts.prescribed_marks
