import Mathlib

/-! Label affine-plane directions by the optional slope, with none for vertical. -/

open Finset
open scoped Classical

namespace Green33AffineSecants

variable {F : Type*} [Field F]

noncomputable def slope (a b : F × F) : Option F := by
  classical
  exact if a.1=b.1 then none else some ((a.2-b.2)/(a.1-b.1))

theorem slope_swap (a b : F × F) : slope a b=slope b a := by
  classical
  unfold slope
  by_cases h : a.1=b.1
  · simp [h]
  rw [if_neg h,if_neg (Ne.symm h),Option.some_inj]
  field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr (Ne.symm h)]
  ring

noncomputable def directions (P : Finset (F × F)) : Finset (Option F) :=
  P.offDiag.image (fun e => slope e.1 e.2)

theorem mem_directions {P : Finset (F × F)} {m : Option F} :
    m∈directions P ↔ ∃ a∈P, ∃ b∈P, a≠b ∧ slope a b=m := by
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp h
    exact ⟨a,(mem_offDiag.mp ab).1,b,(mem_offDiag.mp ab).2.1,(mem_offDiag.mp ab).2.2,rfl⟩
  · rintro ⟨a,ha,b,hb,ne,rfl⟩
    exact mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,ne⟩,rfl⟩

/-- Every direction lost by removing a set of points has an ordered witness
with its first endpoint among the removed points. -/
theorem deletion_loss [Fintype F] {P S : Finset (F × F)} :
    (directions S)ᶜ.card ≤ (directions P)ᶜ.card + (P\S).card*P.card := by
  classical
  let B := ((P\S) ×ˢ P).image (fun e => slope e.1 e.2)
  have cov : (directions S)ᶜ ⊆ (directions P)ᶜ ∪ B := by
    intro m hm
    by_cases absent : m∉directions P
    · exact mem_union_left _ (mem_compl.mpr absent)
    obtain ⟨a,ha,b,hb,ne,sl⟩ := mem_directions.mp (not_not.mp absent)
    apply mem_union_right
    by_cases aS : a∈S
    · have bS : b∉S := fun h => (mem_compl.mp hm) (mem_directions.mpr ⟨a,aS,b,h,ne,sl⟩)
      exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mem_sdiff.mpr ⟨hb,bS⟩,ha⟩,(slope_swap b a).trans sl⟩
    · exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_sdiff.mpr ⟨ha,aS⟩,hb⟩,sl⟩
  exact (card_le_card cov).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le.trans_eq (card_product ..)) _))

end Green33AffineSecants

#print axioms Green33AffineSecants.slope_swap
#print axioms Green33AffineSecants.mem_directions
#print axioms Green33AffineSecants.deletion_loss
