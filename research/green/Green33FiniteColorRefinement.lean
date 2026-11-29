import Mathlib

/-! Refining a colouring of a finite set to a prescribed number of nonempty classes. -/

open Finset
open scoped Classical

namespace Green33BinaryDirections

theorem refine_colors {H I D : Type*} [Fintype I] [Fintype D] [Nonempty D]
    (S : Finset H) (c : H→I) (few : Fintype.card I≤Fintype.card D) (many : Fintype.card D≤S.card) :
    ∃ f : H→D, (∀ a∈S,∀ b∈S,c a≠c b → f a≠f b) ∧ ∀ d, ∃ a∈S,f a=d := by
  classical
  let C := S.image c
  have rep (u : C) : ∃ a∈S, c a=u.val := mem_image.mp u.property
  choose pick inside hit using rep
  let R := C.attach.image pick
  have sub : R ⊆ S := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact inside u
  have small : R.card≤Fintype.card D := card_image_le.trans
    ((card_attach.trans_le (card_le_univ C)).trans few)
  obtain ⟨T,rt,ts,sz⟩ := exists_subsuperset_card_eq sub small many
  let names : T≃D := Fintype.equivOfCardEq (by simpa using sz)
  have inT (u : C) : pick u ∈ T := rt (mem_image.mpr ⟨u,mem_attach ..,rfl⟩)
  let f (a : H) : D := if ha : a∈T then names ⟨a,ha⟩ else
    if hc : c a∈C then names ⟨pick ⟨c a,hc⟩,inT _⟩ else Classical.arbitrary D
  have left (a : H) (ha : a∈S) : c (names.symm (f a)).val=c a := by
    by_cases ht : a∈T
    · simp [f,ht]
    · have hc : c a∈C := mem_image_of_mem _ ha
      simpa [f,ht,hc] using hit (⟨c a,hc⟩:C)
  refine ⟨f,fun a ha b hb ne eq => ne ((left a ha).symm.trans ((congrArg
    (fun d : D => c (names.symm d).val) eq).trans (left b hb))),?_⟩
  intro d
  let a := names.symm d
  exact ⟨a.val,ts a.property,by simp [f,a.property,a]⟩

end Green33BinaryDirections

#print axioms Green33BinaryDirections.refine_colors
