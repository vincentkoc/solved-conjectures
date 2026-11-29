import Green33MixedTranslateCounts

/-! An intersection of a translate of B with C forces collisions in B+C. -/

namespace Green33Projection

open Finset
open scoped Pointwise Classical

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem restricted_map_loss {α β : Type*} [DecidableEq α] [DecidableEq β]
    {Q P : Finset α} (sub : Q ⊆ P) (f : α → β) :
    Q.card + (P.image f).card ≤ P.card + (Q.image f).card := by
  have hit : P.image f ⊆ ((P \ Q).image f) ∪ Q.image f := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases h : x ∈ Q
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,h⟩))
  have cap := (card_le_card hit).trans (card_union_le _ _)
  have rem := card_sdiff_add_card_eq_card sub
  have img : ((P \ Q).image f).card ≤ (P \ Q).card := card_image_le
  omega

def shiftOverlap (B C : Finset G) (t : G) := C.filter fun x => t + x ∈ B

theorem mixed_restriction (B C : Finset G) (full : B+C=univ) {Q : Finset (G × G)}
    (sub : Q ⊆ B ×ˢ C) :
    Q.card + Fintype.card G ≤ B.card*C.card + (Q.image fun p => p.1+p.2).card := by
  have f := restricted_map_loss sub (fun p => p.1+p.2)
  have im : (B ×ˢ C).image (fun p => p.1+p.2) = univ := by
    rw [← full]
    ext z
    simp only [mem_image, Prod.exists, mem_product, mem_add]
    grind
  simpa only [im, card_univ, card_product] using f

theorem shift_overlap_cost (B C : Finset G) (full : B+C=univ) (t : G) :
    (shiftOverlap B C t).card^2 + 2*Fintype.card G ≤
      (shiftOverlap B C t).card + 2*(B.card*C.card) := by
  let T := shiftOverlap B C t
  let pack (p : G × G) := (t+p.1,p.2)
  let Q := (T ×ˢ T).image pack
  have inj : Function.Injective pack := by
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    change (t+x,y) = (t+z,w) at he
    apply Prod.ext
    · exact add_left_cancel (congrArg Prod.fst he)
    · have hy := congrArg Prod.snd he
      exact hy
  have sub : Q ⊆ B ×ˢ C := by
    intro p hp
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_product.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).1⟩
  have raw := mixed_restriction B C full sub
  let pair : Sym2 G → G := Sym2.lift ⟨(·+·),add_comm⟩
  have hit : Q.image (fun p => p.1+p.2) ⊆ T.sym2.image (fun e => t+pair e) := by
    intro z hz
    obtain ⟨_,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_image.mpr ⟨s(x,y), mk_mem_sym2_iff.mpr ⟨hx,hy⟩, (add_assoc t x y).symm⟩
  have cap := (card_le_card hit).trans card_image_le
  have twice : 2*T.sym2.card = T.card*(T.card+1) := by
    rw [card_sym2, mul_comm 2]
    simpa only [Nat.choose_one_right, Nat.add_sub_cancel, Nat.reduceAdd, mul_comm] using
      Nat.choose_succ_right_eq (T.card+1) 1
  have count : Q.card = T.card^2 := by
    change ((T ×ˢ T).image pack).card = _
    rw [card_image_of_injective _ inj, card_product, sq]
  rw [count] at raw
  change T.card^2 + _ ≤ T.card + _
  nlinarith only [raw, cap, twice]

#print axioms restricted_map_loss
#print axioms mixed_restriction
#print axioms shift_overlap_cost

end Green33Projection
