import Green33HyperbolaChords

/-! The number of cyclic product labels lost on deleting points off the hyperbola. -/

open Finset
open scoped Classical

namespace Green33Hyperbola

variable {F : Type*} [Field F] [Fintype F]

noncomputable def chart (P : Finset (F × F)) : Finset Fˣ :=
  univ.filter (fun x => point x ∈ P)

noncomputable def outliers (P : Finset (F × F)) : Finset (F × F) :=
  P.filter (fun a => a.1 * a.2 ≠ 1)

noncomputable def missingProducts (S : Finset Fˣ) : Finset Fˣ :=
  univ.filter (fun t => ¬ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x*y=t)

noncomputable def missingSlopes (P : Finset (F × F)) : Finset Fˣ :=
  univ.filter (fun t => ¬ HasSlope P (-(↑t : F)⁻¹))

theorem chart_balance (P : Finset (F × F)) :
    (chart P).card + (outliers P).card = P.card := by
  classical
  have im : (chart P).image point = P.filter (fun a => a.1*a.2=1) := by
    ext a
    constructor
    · rintro ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by simp [point]⟩
    · intro ha
      obtain ⟨hp,h⟩ := mem_filter.mp ha
      obtain ⟨x,rfl⟩ := chart_nonzero a h
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,hp⟩, rfl⟩
  rw [← card_image_of_injective _ point_injective,im]
  exact card_filter_add_card_filter_not ..

private def label (a b : F × F) := -(a.1-b.1)/(a.2-b.2)

omit [Fintype F] in
private theorem chord_label {a b : F × F} (t : Fˣ) (hn : a.1 ≠ b.1)
    (h : a.2-b.2 = -(↑t:F)⁻¹*(a.1-b.1)) : label a b = t := by
  rw [label,h]
  field_simp [t.ne_zero,sub_ne_zero.mpr hn]

omit [Fintype F] in
private theorem label_swap (a b : F × F) : label a b = label b a := by
  by_cases h : a.2=b.2
  · simp [label,h]
  unfold label
  field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]
  ring

/-- Each missing product is either a missing nonzero slope or is represented
by a chord meeting one of the outliers. -/
theorem missing_products_le (P : Finset (F × F)) :
    (missingProducts (chart P)).card ≤ (missingSlopes P).card + (outliers P).card * P.card := by
  classical
  let bad := (outliers P ×ˢ P).image (fun e => label e.1 e.2)
  have sub : (missingProducts (chart P)).image Units.val ⊆ (missingSlopes P).image Units.val ∪ bad := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    by_cases unrepresented : ¬ HasSlope P (-(↑t:F)⁻¹)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,unrepresented⟩))
    obtain ⟨a,ha,b,hb,hn,h⟩ := not_not.mp unrepresented
    have lab := chord_label t hn h
    have off (x y : F × F) (hx : x ∈ P) (hy : y ∈ P) (hxo : x.1*x.2 ≠ 1)
        (hl : label x y = t) : (↑t : F) ∈ bad :=
      mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_filter.mpr ⟨hx,hxo⟩,hy⟩,hl⟩
    apply mem_union_right
    by_cases h1 : a.1*a.2=1
    · by_cases h2 : b.1*b.2=1
      · obtain ⟨x,rfl⟩ := chart_nonzero a h1
        obtain ⟨y,rfl⟩ := chart_nonzero b h2
        have ne : x ≠ y := fun eq => hn (congrArg (fun u => (point u).1) eq)
        exact ((mem_filter.mp ht).2 ⟨x,mem_filter.mpr ⟨mem_univ _,ha⟩,
          y,mem_filter.mpr ⟨mem_univ _,hb⟩,ne,(chord_iff x y t ne).1 h⟩).elim
      · exact off b a hb ha h2 ((label_swap b a).trans lab)
    · exact off a b ha hb h1 lab
  have hm := (card_le_card sub).trans (card_union_le ..)
  rw [card_image_of_injective _ Units.val_injective,card_image_of_injective _ Units.val_injective] at hm
  exact hm.trans (Nat.add_le_add_left (card_image_le.trans_eq (card_product ..)) _)

end Green33Hyperbola

#print axioms Green33Hyperbola.chart_balance
#print axioms Green33Hyperbola.missing_products_le
