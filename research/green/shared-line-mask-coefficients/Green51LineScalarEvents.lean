import Green51SharedLineRectangles

/-! # Counting scalar and translation choices that cause a specified collision -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {K V : Type*} [Field K] [DecidableEq K] [Fintype K] [AddCommGroup V] [DecidableEq V]

theorem scalar_choices (F : K →+ V) (inj : Function.Injective F) (B : Finset K) {z : V}
    (nz : z≠0) :
    (univ.filter fun s : K => ∃ b ∈ B,F (s*b)=z).card ≤ B.card := by
  classical
  by_cases inF : ∃ x,F x=z
  · obtain ⟨x,hx⟩ := inF
    refine (card_le_card (t := B.image fun b => x/b) ?_).trans card_image_le
    intro s hs
    obtain ⟨b,hb,eq⟩ := (mem_filter.mp hs).2
    have ne : b≠0 := by rintro rfl;exact nz (by simpa using eq.symm)
    exact mem_image.mpr ⟨b,hb,(div_eq_iff ne).mpr (inj (hx.trans eq.symm))⟩
  · have emp : (univ.filter fun s : K => ∃ b ∈ B,F (s*b)=z)=∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro s hs
      obtain ⟨b,_,eq⟩ := (mem_filter.mp hs).2
      exact inF ⟨s*b,eq⟩
    rw [emp,card_empty]
    exact Nat.zero_le _

theorem shift_choices (F : K →+ V) (inj : Function.Injective F) (B : Finset K)
    (o z : V) (s : K) :
    (univ.filter fun t : K => ∃ b ∈ B,o+F (t+s*b)=z).card ≤ B.card := by
  classical
  by_cases hit : ∃ x,o+F x=z
  · obtain ⟨x,hx⟩ := hit
    refine (card_le_card (t := B.image fun b => x-s*b) ?_).trans card_image_le
    intro t ht
    obtain ⟨b,hb,eq⟩ := (mem_filter.mp ht).2
    have same : x=t+s*b := inj (add_left_cancel (hx.trans eq.symm))
    exact mem_image.mpr ⟨b,hb,by rw [same,add_sub_cancel_right]⟩
  · have emp : (univ.filter fun t : K => ∃ b ∈ B,o+F (t+s*b)=z)=∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro t ht
      obtain ⟨b,_,eq⟩ := (mem_filter.mp ht).2
      exact hit ⟨t+s*b,eq⟩
    rw [emp,card_empty]
    exact Nat.zero_le _

theorem difference_layer (F : K →+ V) (s t : K) (B : Finset K) (o : V)
    {u v : V} (hu : ∃ b ∈ B,o+F (t+s*b)=u) (hv : ∃ b ∈ B,o+F (t+s*b)=v) :
    ∃ b ∈ B-B,F (s*b)=u-v := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  refine ⟨x-y,sub_mem_sub hx hy,?_⟩
  rw [mul_sub,F.map_sub,F.map_add,F.map_add]
  abel

end Green51SharedLines

#print axioms Green51SharedLines.scalar_choices
#print axioms Green51SharedLines.shift_choices
#print axioms Green51SharedLines.difference_layer
