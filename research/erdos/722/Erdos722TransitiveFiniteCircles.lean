import Erdos722FiniteCircleCoordinates
import Erdos722QuadraticCircleCounts

/-! Scalar homotheties and translations carry one finite circle uniquely to
each other circle off infinity in an even-order quadratic subline plane. -/
namespace Erdos722.OffPencil
open Finset Matrix OnePoint HoleGeometry SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
variable (E : Subfield K) [Fintype E]

theorem finite_circle_orbit (quadratic : Fintype.card K=(Fintype.card E)^2)
    (A : Finset K) (member : liftSet A∈design E) :
    (univ : Finset (Eˣ×K)).image (fun s ↦ liftSet (similar E A s)) =
      (design E).filter (fun B ↦ ∞∉B) := by
  let q := Fintype.card E
  have st := Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))
  have size : A.card=q+1 := by simpa only [liftSet,card_map] using st.1 _ member
  have zero : (q : K)=0 := by exact_mod_cast congrArg E.subtype (FiniteField.cast_card_eq_zero E)
  have inj : Function.Injective (fun s ↦ liftSet (similar E A s)) := (lift_injective (K:=K)).comp (similar_injective E A size zero)
  have two : 2≤q := Fintype.one_lt_card
  have ord : Fintype.card (OnePoint K)=q^2+1 := Fintype.card_option.trans (congrArg (·+1) quadratic)
  obtain ⟨_,_,count⟩ := quadratic_design_counts two ord (design E) st ∞
  apply eq_of_subset_of_card_le
  · intro B hb
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hb
    refine mem_filter.mpr ⟨?_,lift_avoids _⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(liftSet A).card by rw [st.1 _ member];omega)
    have az : (a.val:K)≠0 := by exact_mod_cast a.ne_zero
    change liftSet (scalarImage (a.val:K) b A)∈design E
    rw [lift_scalar _ _ az]
    exact sends_projective E (affineMatrix _ _ az) x _ member hx
  · rw [count,card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_units,quadratic]
    exact le_of_eq (mul_comm _ _)

theorem finite_circle_unique (quadratic : Fintype.card K=(Fintype.card E)^2)
    (A : Finset K) (member : liftSet A∈design E)
    (B : Finset (OnePoint K)) (hb : B∈design E) (finite : ∞∉B) :
    ∃! s : Eˣ×K,liftSet (similar E A s)=B := by
  have belongs : B∈(design E).filter (fun C ↦ ∞∉C) := mem_filter.mpr ⟨hb,finite⟩
  rw [←finite_circle_orbit E quadratic A member] at belongs
  obtain ⟨s,_,hs⟩ := mem_image.mp belongs
  have st := Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))
  have size : A.card=Fintype.card E+1 := by simpa only [liftSet,card_map] using st.1 _ member
  have zero : (Fintype.card E:K)=0 := by exact_mod_cast congrArg E.subtype (FiniteField.cast_card_eq_zero E)
  exact ⟨s,hs,fun t ht ↦ similar_injective E A size zero (lift_injective (ht.trans hs.symm))⟩

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.finite_circle_orbit
#print axioms Erdos722.OffPencil.finite_circle_unique
